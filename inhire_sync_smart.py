"""
Inhire | Sincronizador de candidatos em OFFER -> Google Sheets | versão para o Code Executor do SMART
(derivada de inhire_sync.py, original intacto: a lógica de mapeamento é a mesma, já testada).

SOMENTE LEITURA no Inhire. Varre as vagas abertas, acha quem está na etapa Offer e grava (upsert pela Chave
vaga*talento) uma linha por candidato na aba da planilha, já com a nota das entrevistas do Scorecard em letra
(A+/A/B+/B/C/C-) nas colunas HR Interview, 1º HM Interview, 2º HM Interview (If Any) e Final Interview. Sem arquivo, sem .env, sem gspread:
a planilha é lida e gravada sozinha via service account (API REST, só requests + stdlib).

INPUT VARIABLES (todas String; o que vier vazio usa o DEFAULTS abaixo)
  mode                  live | dry          (padrão: live; dry = lê o Inhire, não grava na planilha)
  inhire_email          e-mail do usuário de serviço do Inhire
  inhire_password       senha
  inhire_tenant         padrão: shopee
  gsheet_id             id da planilha de destino
  gsheet_tab            aba de destino (criada se não existir)
  service_account_json  conteúdo do service_account.json (planilha compartilhada com o client_email, como Editor)
  job_ids               opcional: só estas vagas (ids separados por vírgula). Vazio = todas as abertas
  only_email            opcional: só o candidato com este e-mail (use com job_ids, para teste)
  usar_hris             on/off (padrão off): lê a aba HRIS da própria planilha (nome <-> e-mail)
  workers               consultas em paralelo (padrão 16)
  rps                   limite de requisições por segundo ao Inhire (padrão 20, que é o limite do Inhire)
  time_budget           segundos: depois disso não inicia vaga nova; o que ficou volta na próxima rodada (padrão 200)

OUTPUT VARIABLES (todas String)
  summary   log da execução
  status    OK | PARCIAL (tempo esgotado ou algum erro) | ERRO
"""

import base64
import concurrent.futures
import hashlib
import html
import json
import logging
import random
import re
import threading
import time
import unicodedata
import urllib.parse
import uuid
from datetime import datetime, timedelta, timezone

import requests

# ============ VALORES FIXOS (variáveis que chegarem preenchidas no nó têm prioridade sobre estas) ============
VERSAO = '2026-12-23-a'    # aparece no log: confirma qual arquivo está colado no SMART
DEFAULTS = {
    "mode": "live",
    "inhire_tenant": "shopee",
    "inhire_email": "",      # PREENCHA (usuário de API do Inhire)
    "inhire_password": "",   # PREENCHA
    "gsheet_id": "1e31hT2jueJaNu4oNeRAS9jhPTzfKW8UxMYn1my1v0T0",
    "gsheet_tab": "Inhire - Sync",
    # PREENCHA: cole o conteúdo inteiro do service_account.json entre as aspas triplas
    # (a planilha precisa estar compartilhada com o client_email dele, como Editor)
    "service_account_json": r'''''',
    "workers": "16",
    "rps": "20",
    "time_budget": "200",
}

API = 'https://api.inhire.app'
AUTH = 'https://auth.inhire.app'
BRT = timezone(timedelta(hours=-3))
LOG = logging.getLogger('inhire_sync')

ABA_PADRAO = 'Inhire Sync'
ABA_HRIS = 'HRIS'
SOURCERS_SHEET_ID = '1nqCOecbLSBJElGwzhoXnxRNLsJe9ZJyFTGNHvATbAfA'   # planilha "Dropdowns" (compartilhada com a conta de serviço)
ABA_SOURCERS = 'sourcers'   # A = nome, B = e-mail dos sourcers
ABA_TRAVA = '_lock'         # aba com a célula de trava entre execuções (criada sozinha)
TRAVA_VALIDADE = 90         # segundos: trava mais velha que isso é de uma execução que morreu

# ----------------------------------------------------------------------------
# MAPEAMENTO (mesmo do Apps Script que já foi testado)
# ----------------------------------------------------------------------------

# Campos que vêm de lugares fixos da API (não por nome)
CAMPOS_DIRETOS = [
    'Position ID (ATS)', 'TICKET ID', 'CARGO ADP', 'HC Type', 'Job Opening Date',
    'Candidate Full Name', 'Candidate e-mail', 'Candidate ID (ATS)', 'Attempt Date',
    'Linkedin or CV Link:', 'Expected Gross Monthly Salary', 'CPF Candidate',
]

# Campos encontrados por nome (campos personalizados do card, da vaga e da requisição)
CAMPOS_POR_NOME = [
    'External Job Name', 'Exclusive Target?', 'Who is the person to be replaced?', 'Sub-team', 'Peers',
    'Who is the most senior person the candidate will lead? (If is going to lead)', 'Entity',
    'Location Code', 'Shift', 'Reason to Hire', "Leader's Name", 'Reports to (learder e-mail)',
    'Offer attempt', "Candidate's Current Company", "Candidate's Current Position", 'Nationality',
    'KYE Status', 'Start Date', 'Declared Gender', 'Declared Sex Orientation', 'Fresh Grad',
    'Diversity Pool', 'In case of PCD (Detail the disability)',
    '(If necessary) describe any adaptation to work', 'Recruiting Channel',
    'In case of Vendor or Referral name', 'Recruiter Responsible e-mail',
]

# Entrevistas (do Scorecard): para cada etapa, o entrevistador e ao lado a letra da nota. Os nomes das colunas de nota
# são os da seção Interview da aba Offer.
COLUNAS_SCORECARD = ['HR Interviewer', 'HR Interview', '1º HM Interviewer', '1º HM Interview',
                     '2º HM Interviewer (If Any)', '2º HM Interview (If Any)', 'Final Interviewer', 'Final Interview']

# Ordem das colunas da aba (depois de Chave e Atualizado em)
COLUNAS_CAMPOS = CAMPOS_DIRETOS + [c for c in CAMPOS_POR_NOME if c not in CAMPOS_DIRETOS]
# Dados pessoais do candidato (mesmas colunas e regras do exportador de admissão): talento, formulários (inscrição e
# complementar), formulário de diversidade e card. Só entra o que existe: vazio no Inhire não apaga a célula da planilha.
COLUNAS_PESSOAIS = ['Nome completo', 'E-mail', 'Telefone', 'Nome social', 'País de nacionalidade', 'Gênero',
                    'Raça/etnia', 'PCD', 'Data de nascimento', 'Estado de nascimento', 'RG', 'Endereço: rua',
                    'Endereço: número', 'Endereço: complemento', 'Endereço: bairro', 'Endereço: cidade',
                    'Endereço: estado', 'Endereço: CEP', 'Adaptação necessária para o trabalho (PCD)']
# Recrutadores (mesmas colunas do exportador de admissão).
COLUNAS_RECRUTADOR = ['Recrutador responsável (e-mail)', 'E-mail de outro recrutador (se conduziu a vaga)']

def valor_da_celula(h, linha, velho):
    """Valor a gravar na célula. Coluna sem valor no Inhire mantém o que já está na planilha (inclusive as colunas que
    não são nossas). As de COLUNAS_NA sem nada viram 'N/A', e 'N/A' nunca troca um valor real que já esteja na célula."""
    if h in COLUNAS_VAZIAS:             # nunca 'N/A': vazio sem valor no Inhire (e limpa o 'N/A' de rodadas antigas)
        v = (linha[h] or ('' if h in COLUNAS_NOTAS else velho)) if h in linha else velho    # a nota some com a avaliação; o resto preserva o digitado    # valor digitado à mão fica quando o Inhire não tem
        return '' if str(v if v is not None else '').strip() in ('', 'N/A') else v
    if h not in linha:                  # coluna que não é nossa (ou não lida nesta rodada): preserva; vazia, vira N/A se for de COLUNAS_NA
        return velho if str(velho).strip() or h not in COLUNAS_NA else 'N/A'
    novo = linha[h]
    if h in COLUNAS_NA and not str(novo if novo is not None else '').strip():
        novo = 'N/A'
    if novo in ('N/A', 'Não informado') and h not in COLUNAS_SCORECARD and str(velho).strip() not in ('', 'N/A', 'Não informado'):
        return velho                    # a nota do scorecard é só do Inhire: some se a avaliação some; as demais são protegidas
    return novo


COLUNAS = ['Chave', 'Atualizado em', 'Job Name'] + COLUNAS_CAMPOS + COLUNAS_PESSOAIS + COLUNAS_RECRUTADOR + COLUNAS_SCORECARD

# Toda coluna de dados sem valor vai como 'N/A' em vez de em branco (ver valor_da_celula). Só ficam de fora os
# identificadores e a data de controle. Para uma coluna deixar de receber N/A, acrescente o nome aqui.
COLUNAS_SEM_NA = ['Chave', 'Atualizado em', 'Job Name', 'Position ID (ATS)', 'Candidate ID (ATS)', 'Attempt Date']
# Colunas da planilha Offer com lista fechada, data ou nota (resultado da entrevista): 'N/A' é recusado lá ("Valor fora da lista permitida").
# Sem valor ficam vazias.
COLUNAS_NOTAS = [c for c in COLUNAS_SCORECARD if 'Interviewer' not in c]    # só as notas; os entrevistadores seguem com N/A
COLUNAS_VAZIAS = ['Fresh Grad', 'Start Date'] + COLUNAS_NOTAS
COLUNAS_SEM_NA = COLUNAS_SEM_NA + COLUNAS_VAZIAS
COLUNAS_NA = [c for c in COLUNAS if c not in COLUNAS_SEM_NA]

# Nomes alternativos (já normalizados: sem acento, minúsculo) que um campo do Inhire pode ter.
# Se aparecer um campo do Inhire que deveria ir para a aba, acrescente o nome aqui.
SINONIMOS = {
    'External Job Name': ['external job name', 'nome externo da vaga', 'qual o titulo mais comum para essa posicao no mercado'],
    'Exclusive Target?': ['exclusive target', 'exclusive target?', 'target exclusivo'],
    'Who is the person to be replaced?': ['person to be replaced', 'quem sera substituido', 'pessoa substituida',
                                          'substituicao', 'substituicao de', 'replacement of'],
    'Sub-team': ['sub team', 'subteam', 'sub time', 'subtime'],
    'Peers': ['peers'],
    'Who is the most senior person the candidate will lead? (If is going to lead)': ['most senior person', 'pessoa mais senior'],
    'Entity': ['entity', 'entidade', 'legal entity'],
    'Location Code': ['location code', 'codigo da localidade', 'localidade', 'localizacao'],
    'Shift': ['shift', 'escala', 'turno', 'horario de trabalho'],
    'Reason to Hire': ['reason to hire', 'motivo da contratacao', 'justificativa da vaga', 'justificativa'],
    "Leader's Name": ['leader s name', 'leader name', 'nome do lider', 'nome do gestor', 'gestor'],
    'Reports to (learder e-mail)': ['reports to', 'leader', 'lider', 'e mail do lider', 'email do lider',
                                    'e mail do gestor', 'email do gestor', 'leader e mail'],
    'Offer attempt': ['offer attempt', 'tentativa de offer', 'tentativa da offer', 'tentativa da oferta'],
    "Candidate's Current Company": ['current company'],      # 'empresa atual' casava com 'Mobilidade - Empresa atual'
    "Candidate's Current Position": ['current position', 'cargo atual'],
    'Nationality': ['nationality', 'nacionalidade'],
    'KYE Status': ['kye status', 'kye', 'status do kye'],
    'Start Date': ['start date', 'data de inicio', 'data de entrada'],
    'Declared Gender': ['declared gender', 'identidade de genero', 'genero'],
    'Declared Sex Orientation': ['declared sex orientation', 'orientacao sexual'],
    'Fresh Grad': ['fresh grad', 'recem formado'],
    'Diversity Pool': ['diversity pool', 'grupos de diversidade', 'pool de diversidade'],
    'In case of PCD (Detail the disability)': ['pcd', 'pessoa com deficiencia'],
    '(If necessary) describe any adaptation to work': ['adaptation to work', 'adaptacao'],
    'Recruiting Channel': ['recruiting channel', 'canal de recrutamento', 'canal', 'origem'],
    'In case of Vendor or Referral name': ['vendor or referral', 'nome da indicacao', 'nome do indicador'],
    'Recruiter Responsible e-mail': ['recruiter responsible', 'recrutador', 'e mail do recrutador',
                                     'email do recrutador', 'recrutador responsavel'],
    'Expected Gross Monthly Salary': ['expected gross monthly salary', 'pretensao salarial', 'pretensao',
                                      'salary expectation', 'expectativa salarial'],
}

# Valor do Inhire -> valor exato da lista (dropdown) da aba Offer. Complete conforme necessário.
CONVERSOES = {
    'Location Code': {'B32': 'BR > Sao Paulo > Birmann 32'},
    'Entity': {},
    'Shift': {},
    'Nationality': {'Brasil': 'Brazilian', 'Brazil': 'Brazilian', 'Brasileiro': 'Brazilian', 'Brasileira': 'Brazilian'},
}

IGNORAR_CHAVES = {'jobs', 'diversity', 'stages', 'postingPage', 'history', 'statusHistory',
                  'pendencies', 'linkedinSettings'}


# ----------------------------------------------------------------------------
# UTILITÁRIOS
# ----------------------------------------------------------------------------

def normalizar(s):
    s = unicodedata.normalize('NFD', str(s).lower())
    s = ''.join(ch for ch in s if unicodedata.category(ch) != 'Mn')
    return re.sub(r'[^a-z0-9]+', ' ', s).strip()


def para_data_br(v):
    """ISO (com ou sem hora) -> dd/mm/aaaa (horário de Brasília). Outros formatos passam como vieram."""
    if v is None or v == '':
        return ''
    s = str(v).strip()
    if re.match(r'^\d{4}-\d{2}-\d{2}T', s):
        try:
            return datetime.fromisoformat(s.replace('Z', '+00:00')).astimezone(BRT).strftime('%d/%m/%Y')
        except ValueError:
            return s
    m = re.match(r'^(\d{4})-(\d{2})-(\d{2})$', s)
    if m:
        return f'{m.group(3)}/{m.group(2)}/{m.group(1)}'
    return s


def para_numero(v):
    """'R$ 5.500,00' -> 5500.0 ; se não der, devolve o valor original."""
    if isinstance(v, (int, float)) and not isinstance(v, bool):
        return v
    s = re.sub(r'[^\d,.\-]', '', str(v)).replace('.', '').replace(',', '.')
    try:
        return float(s)
    except ValueError:
        return v


def coletar_campos(obj, origem, out=None):
    """Junta tudo que tem cara de 'campo com valor': {name|question|title|label, value|answer|response}."""
    out = [] if out is None else out
    vistos = {(o['origem'], o['nome'], str(o['valor'])) for o in out}

    def visitar(o, prof):
        if prof > 8:
            return
        if isinstance(o, list):
            for x in o:
                visitar(x, prof + 1)
            return
        if not isinstance(o, dict):
            return
        nome = next((o[k] for k in ('name', 'question', 'title', 'label')
                     if isinstance(o.get(k), str) and o.get(k)), None)
        if 'value' in o:
            bruto = o['value']
        elif 'answer' in o:
            bruto = o['answer']
        else:
            bruto = o.get('response')
        if nome and bruto is not None and not isinstance(bruto, (dict, list)):
            valor = o['label'] if ('value' in o and isinstance(o.get('label'), str)
                                   and o['label'] != '' and o.get('name')) else bruto
            if str(valor).strip() != '':
                chave = (origem, nome, str(valor))
                if chave not in vistos:
                    vistos.add(chave)
                    out.append({'origem': origem, 'nome': nome, 'valor': valor})
        for k, v in o.items():
            if k in IGNORAR_CHAVES:
                continue
            visitar(v, prof + 1)

    visitar(obj, 0)
    return out


def achar_campo(todos, rotulo):
    """Acha, na lista (já em ordem de prioridade), o campo que corresponde ao rótulo da aba Offer."""
    sins = SINONIMOS.get(rotulo, []) + [normalizar(rotulo)]
    for t in todos:                       # 1ª passada: nome idêntico a um sinônimo
        if normalizar(t['nome']) in sins:
            return t
    for t in todos:                       # 2ª passada: nome contém um sinônimo longo
        n = normalizar(t['nome'])
        if any(len(s) >= 8 and s in n for s in sins):
            return t
    return None


def procurar_salario(o):
    """Procura pretensão salarial em campos com nome de salário/pretensão (ignora o objeto 'jobs')."""
    if isinstance(o, list):
        for x in o:
            r = procurar_salario(x)
            if r is not None:
                return r
        return None
    if not isinstance(o, dict):
        return None
    nome = o.get('name')
    if isinstance(nome, str) and re.search(r'pretens|salar', nome, re.I) and o.get('value') not in (None, ''):
        return o['value']
    for k, v in o.items():
        if k == 'jobs':
            continue
        if (re.search(r'salary|salario|salário|pretens', k, re.I)
                and isinstance(v, (int, float, str)) and not isinstance(v, bool) and v not in ('', 0)):
            return v
        r = procurar_salario(v)
        if r is not None:
            return r
    return None


class Hris:
    """Aba HRIS: coluna A = nome, coluna B = e-mail."""

    def __init__(self, linhas=None):
        self.por_email = {}
        self.por_nome = {}
        self.por_id = {}
        self.sourcers = {}                 # e-mail -> nome (aba "sourcers"); preenchido pelo main
        for r in (linhas or []):
            nome = str(r[0]).strip() if len(r) > 0 else ''
            email = str(r[1]).strip().lower() if len(r) > 1 else ''
            if email:
                self.por_email.setdefault(email, nome)
                if len(r) > 2 and r[2]:
                    self.por_id.setdefault(str(r[2]), email)        # coluna C (opcional): id do usuário no Inhire
            if nome:
                self.por_nome.setdefault(normalizar(nome), email)

    def email_por_id(self, id_usuario):
        return self.por_id.get(str(id_usuario or ''), '')

    def nome(self, email):
        return self.por_email.get(str(email).strip().lower(), '')

    def email(self, nome):
        return self.por_nome.get(normalizar(nome), '')


CANAL_ATS = 'Aplication on the ATS or Careers'                  # (sic) é assim que está na lista da Offer
CANAL_RECRUTADOR = 'Linkedin (Hunted by Recruiter)'
CANAL_SOURCER = 'Linkedin (Hunted by Sourcer)'
CANAL_INDICACAO = 'Referred by a Shopee employee (including Recruiter referral)'


def ler_sourcers(linhas):
    """Linhas da aba 'sourcers' (A = nome, B = e-mail) -> {e-mail: nome}. O cabeçalho cai fora por não ter '@'."""
    return {str(r[1]).strip().lower(): str(r[0]).strip() for r in (linhas or [])
            if len(r) > 1 and '@' in str(r[1])}


def canal_de_recrutamento(jt, hris):
    """Origem do candidato no Inhire -> (Recruiting Channel, nome do sourcer ou ''). Site = ATS; indicação = indicação;
    o resto é hunting: de alguém da lista de sourcers é 'Hunted by Sourcer' (com o nome dele), senão 'Hunted by Recruiter'."""
    fonte = jt.get('source')
    if fonte == 'jobPage':
        return CANAL_ATS, ''
    if fonte in ('direct-referral', 'referral'):
        return CANAL_INDICACAO, ''
    quem = str(hris.email_por_id(jt.get('userId')) or '').lower()
    if quem and quem in getattr(hris, 'sourcers', {}):
        return CANAL_SOURCER, str(jt.get('userName') or hris.sourcers[quem]).strip()
    return CANAL_RECRUTADOR, ''


# código no começo da localidade (ex.: SOC-PR1, HUB-LSP-19, FMH-SAO-V49, FBS-GO3), seguido de hífen, espaço ou fim
CODIGO_LOCALIDADE = re.compile(r'^([A-Z]{3}-(?:[A-Z]{2,4}-)?[A-Za-z]*\d+)(?=[-\s]|$)')


# nomes antigos das duas sedes -> valor fixo da lista da planilha (chave sem acento nem pontuação)
LOCALIDADES_FIXAS = {'plaza': 'BR > Sao Paulo > Plaza', 'corporate plaza': 'BR > Sao Paulo > Plaza',
                     'b32': 'BR > Sao Paulo > Birmann 32', 'corporate b32': 'BR > Sao Paulo > Birmann 32',
                     'corporate sp b32': 'BR > Sao Paulo > Birmann 32'}


def ajustar_valor(rotulo, v, hris):
    s = str(v).strip()
    if rotulo == 'Sub-team':
        s = re.sub(r'\s*[›»→]\s*', ' > ', s)
    conv = CONVERSOES.get(rotulo, {})
    if s in conv:
        return conv[s]
    if rotulo == 'Location Code':                          # a Offer pede só o código: 'SOC-PR1-SoC_PR_Curitiba' -> 'SOC-PR1'
        if normalizar(s) in LOCALIDADES_FIXAS:
            return LOCALIDADES_FIXAS[normalizar(s)]
        s = re.sub(r'\s*[›»→]\s*', ' > ', s)               # Plaza e Birmann 32 são fixos na planilha, com '>' e não '›'
        cod = CODIGO_LOCALIDADE.match(s)
        if cod:
            return cod.group(1)
    if rotulo == 'Reports to (learder e-mail)':
        return s.lower() if '@' in s else s          # só e-mail vai em minúsculas; um nome mantém as maiúsculas
    if rotulo == 'Who is the person to be replaced?' and '@' in s:
        return hris.nome(s) or s
    if rotulo == 'Recruiter Responsible e-mail' and '@' not in s:
        return hris.email(s)
    return s if rotulo in ('Sub-team', 'Location Code') else v


TIPOS_DE_VAGA = {'replacement', 'expansion', 'new', 'new hire', 'new headcount', 'other', 'outro', 'substituicao', 'aumento de quadro',
                 'na', 'n a', 'nao', 'nenhum', 'none'}    # "NA" e parecidos = ninguém sendo substituído


def motivo_para_hc(motivo):
    m = str(motivo or '').lower()
    if m == 'replacement':
        return 'Replacement'
    if m in ('expansion', 'new') or m.startswith('new'):
        return 'New Headcount'
    return ''


# ----------------------------------------------------------------------------
# MONTAGEM DA LINHA DE UM CANDIDATO
# ----------------------------------------------------------------------------

def id_curto(job_id):
    """ID curto da vaga, o mesmo que o Inhire mostra na tela ("ID 0ca66f"): os 6 primeiros caracteres do id da vaga."""
    return str(job_id or '')[:6]


def _texto_resposta(a):
    if not isinstance(a, dict):
        return '' if a is None else str(a).strip()
    if isinstance(a.get('boolean'), bool):
        return 'Sim' if a['boolean'] else 'Não'
    for k in ('text', 'number', 'email', 'date', 'url', 'phone_number'):
        if a.get(k) not in (None, ''):
            return str(a[k]).strip()
    if isinstance(a.get('choice'), dict):
        return str(a['choice'].get('label') or a['choice'].get('other') or '').strip()
    if isinstance(a.get('choices'), list):
        return ', '.join(str(c.get('label')) for c in a['choices'] if c.get('selected', True) and c.get('label'))
    return ''


def _perguntas_respostas(o):
    """Percorre as respostas dos formulários e devolve (pergunta, resposta)."""
    if isinstance(o, dict):
        q = o.get('question')
        if isinstance(q, dict) and 'answer' in o:
            yield (q.get('title') or q.get('ref') or ''), _texto_resposta(o.get('answer'))
        for v in o.values():
            if isinstance(v, (dict, list)):
                yield from _perguntas_respostas(v)
    elif isinstance(o, list):
        for x in o:
            yield from _perguntas_respostas(x)


def campos_dos_formularios(forms):
    """Colunas do Offer que vêm dos formulários do candidato (inscrição e complementar)."""
    saida = {}
    for titulo, resp in _perguntas_respostas(forms or {}):
        n = normalizar(titulo)
        if not resp:
            continue
        if 'pais de nacionalidade' in n:
            saida['Nationality'] = resp
        elif n.startswith('empresa atual'):
            saida["Candidate's Current Company"] = resp
        elif 'concluiu o ensino superior' in n:
            saida['Fresh Grad'] = 'Sim' if normalizar(resp) == 'sim' else 'Não'
        elif 'caso tenha se declarado pessoa com deficiencia' in n and 'tipo' in n:
            saida['In case of PCD (Detail the disability)'] = resp
    return saida


DIVERSIDADE_OFFER = {'genderIdentity': 'Declared Gender', 'sexualOrientation': 'Declared Sex Orientation'}


def campos_da_diversidade(talent):
    """Gênero e orientação do formulário de diversidade, guardado no talento (diversityFormResponse)."""
    saida = {}
    for r in ((talent or {}).get('diversityFormResponse') or {}).get('responses') or []:
        col = DIVERSIDADE_OFFER.get(str((r.get('question') or {}).get('diversityGroup')))
        a = r.get('answer')
        titulo = a.get('title') if isinstance(a, dict) else a
        if col and titulo not in (None, ''):
            saida[col] = str(titulo).strip()
    return saida


def _forms_da_vaga(cli, job_id, talent_id):
    try:
        status, resp = cli.chamar('GET', f'/forms/responses/job-talent-id/{job_id}*{talent_id}')
        return resp if status == 200 and isinstance(resp, dict) else {}
    except Exception:
        return {}


def buscar_forms(cli, job_id, talent_id, talent=None):
    """Respostas dos formulários do candidato. Se a candidatura desta vaga não tem nenhuma resposta, usa a da outra
    candidatura do mesmo talento com mais respostas (o formulário pode ter sido respondido numa vaga irmã).
    Qualquer falha devolve {} (não derruba a linha)."""
    forms = _forms_da_vaga(cli, job_id, talent_id)
    if any(r for _, r in _perguntas_respostas(forms)):
        return forms
    melhor, n_melhor = forms, 0
    for jb in (talent or {}).get('jobs') or []:
        outro = jb.get('id') or jb.get('jobId') if isinstance(jb, dict) else None
        if outro and outro != job_id:
            f = _forms_da_vaga(cli, outro, talent_id)
            n = sum(1 for _, r in _perguntas_respostas(f) if r)
            if n > n_melhor:
                melhor, n_melhor = f, n
    return melhor


def hris_do_inhire(cli):
    """Nome <-> e-mail a partir dos usuários do Inhire (usado no lugar da aba HRIS, que nem todos conseguem ler)."""
    try:
        for prefixo in ('Bearer ', ''):
            r = cli.http.get(f'{AUTH}/users', headers={'Authorization': prefixo + cli._token(), 'X-Tenant': cli.tenant}, timeout=60)
            if r.status_code == 200 and isinstance(r.json(), list):
                return Hris([[u.get('name'), u.get('email'), u.get('id')] for u in r.json()
                             if u.get('active') is not False and u.get('name') and u.get('email')])
    except Exception:
        pass
    return Hris()


# pergunta do formulário (já normalizada: sem acento nem pontuação) -> coluna. A primeira regra que casar vence.
REGRAS_FORM_PESSOAL = [
    ('Data de nascimento', ['data de nascimento']), ('Estado de nascimento', ['estado de nascimento']),
    ('RG', ['rg']), ('Endereço: rua', ['endereco nome da rua', 'endereco rua']),
    ('Endereço: número', ['endereco numero']), ('Endereço: complemento', ['endereco complemento']),
    ('Endereço: bairro', ['endereco bairro']), ('Endereço: cidade', ['endereco cidade']),
    ('Endereço: estado', ['endereco estado']), ('Endereço: CEP', ['endereco cep']),
    ('Nome social', ['nome social']), ('País de nacionalidade', ['pais de nacionalidade']),
    ('Gênero', ['identidade de genero', 'genero']), ('Raça/etnia', ['raca', 'etnia']), ('PCD', ['pcd', 'deficiencia']),
]
IGNORAR_PERGUNTA = ('especificacao', 'laudo', 'exame', 'orientacao')    # perguntas parecidas que não são a resposta
DIVERSIDADE_PESSOAL = {'genderIdentity': 'Gênero', 'colourAndEthnicity': 'Raça/etnia', 'peopleWithDisability': 'PCD'}


def _diversidade(o):
    """Gênero, raça/etnia e PCD do formulário de diversidade (campo diversityFormResponse)."""
    saida = {}
    for r in ((o or {}).get('diversityFormResponse') or {}).get('responses') or []:
        col = DIVERSIDADE_PESSOAL.get(str((r.get('question') or {}).get('diversityGroup')))
        a = r.get('answer')
        titulo = a.get('title') if isinstance(a, dict) else a
        if col and titulo not in (None, ''):
            saida[col] = str(titulo).strip()
    return saida


def dados_pessoais(jt, talent, forms):
    """Colunas de dados pessoais com valor no Inhire (vazio fica de fora, para não apagar o que já está na planilha)."""
    saida = {}
    for titulo, resp in _perguntas_respostas(forms or {}):
        n = normalizar(titulo)
        if not resp or any(s in n for s in IGNORAR_PERGUNTA):
            continue
        for col, chaves in REGRAS_FORM_PESSOAL:
            if col not in saida and any((n == k or n.startswith(k)) if k == 'rg' else k in n for k in chaves):
                saida[col] = resp
                break
    if re.match(r'^\d{4}-\d{2}-\d{2}', saida.get('Data de nascimento', '')):
        saida['Data de nascimento'] = para_data_br(saida['Data de nascimento'][:10])   # só o dia: a API pode mandar hora
    # a diversidade fica na candidatura (inscrição pela página da vaga) ou, se não houver, no cadastro do talento
    for col, val in (_diversidade(jt) or _diversidade(talent)).items():
        saida[col] = f"{val} - {saida[col]}" if (col == 'PCD' and saida.get(col)) else val    # PCD: "Sim - <tipo>"
    tel = re.sub(r'\D', '', str(talent.get('phone') or ''))
    saida.update({
        'Telefone': tel[2:] if tel.startswith('55') and len(tel) in (12, 13) else tel,    # sem o +55: só DDD + número
        'Adaptação necessária para o trabalho (PCD)': next(
            (str(c.get('value')).strip() for c in (jt or {}).get('customFields') or []
             if c.get('name') == 'Adaptação necessária para o trabalho (PCD)' and c.get('value') not in (None, '')), ''),
    })
    return {k: v for k, v in saida.items() if str(v or '').strip()}


CAMPO_NUM_REQ = 'Numero da Requisição'


def requisicao_do_candidato(job, jt, buscar):
    """Requisição de onde sair os dados do candidato. Vaga com várias requisições: vale a que o recrutador indicou no card
    pelo "ID" que o Inhire mostra na requisição (= os 4+ primeiros caracteres do id dela, ex.: 1658); até 3 caracteres
    vale o número do nome, o '1' de '(1/2)'. Vazio ou inexistente: a 1ª, com aviso.
    `buscar(id)` devolve a requisição (com cache). Devolve (requisição, aviso)."""
    ids = [r.get('id') for r in job.get('requisitions') or [] if r.get('id')]
    if not ids:
        return {}, ''
    if len(ids) == 1:
        return buscar(ids[0]), ''
    campo = next((valor_simples(c.get('value')) for c in (jt or {}).get('customFields') or [] if c.get('name') == CAMPO_NUM_REQ), '')
    txt = re.sub(r'[^0-9a-z]', '', str(campo or '').lower())
    if not txt:
        return buscar(ids[0]), f'vaga com {len(ids)} requisições e "{CAMPO_NUM_REQ}" vazio no card: usada a 1ª'
    for rid in ids:
        if len(txt) >= 4:
            if rid.replace('-', '').lower().startswith(txt):
                return buscar(rid), ''
            continue
        req = buscar(rid)
        n = re.search(r'\((\d+)/\d+\)\s*$', str(req.get('name') or ''))
        if n and txt.isdigit() and int(n.group(1)) == int(txt):
            return req, ''
    return buscar(ids[0]), f'"{CAMPO_NUM_REQ}" = {txt} não existe entre as {len(ids)} requisições: usada a 1ª'


def montar_linha(job, req, jt, talent, talent_id, hris, hoje=None, forms=None):
    """Devolve (dict rótulo -> valor, lista de campos do Inhire que ficaram sem destino)."""
    hoje = hoje or datetime.now(BRT).strftime('%d/%m/%Y')
    req = req or {}
    jt = jt or {}
    talent = talent or {}
    # campos do card com valor em objeto/lista (seleção, caixa de seleção) viram texto, para a busca por nome enxergá-los
    jt = dict(jt, customFields=[dict(x, value=valor_simples(x.get('value'))) if isinstance(x, dict) else x
                                for x in jt.get('customFields') or []])

    def campo_req(nome):
        for cf in (req.get('customFields') or []):
            if cf.get('name') == nome:
                return cf.get('value') or ''
        return ''

    jt_talent = jt.get('talent') or {}
    doc = ((talent.get('document') or {}).get('value')
           or (jt_talent.get('document') or {}).get('value')
           or str(jt_talent.get('documentId') or '').split('*')[0])
    user = talent.get('linkedinUsername') or jt_talent.get('linkedinUsername') or ''
    pos = (job.get('positions') or [{}])[0]
    req_pos = ((req.get('positions') or [{}])[0])
    motivo = pos.get('reason') or req_pos.get('reason') or ''
    alvo = jt.get('targetSalary') if isinstance(jt.get('targetSalary'), dict) else {}
    salario = alvo.get('value') if alvo.get('value') not in (None, '') else procurar_salario(jt)   # pretensão salarial do card
    if salario is None:
        salario = procurar_salario(talent)

    linha = {
        'Chave': f"{id_curto(job.get('id'))}*{talent_id or ''}",
        'Job Name': job.get('name') or '',
        'Position ID (ATS)': id_curto(job.get('id')),
        'TICKET ID': campo_req('Ticket ID'),
        'CARGO ADP': campo_req('Cargo ADP') or job.get('name') or '',   # a requisição é a fonte da verdade; o nome da vaga só se faltar
        'HC Type': motivo_para_hc(motivo),
        # data de abertura da requisição no PSC (fonte da verdade); a da vaga só se faltar. [:10] evita o deslocamento de fuso
        'Job Opening Date': (para_data_br(str(campo_req('Data de abertura da Requisição no PSC') or '')[:10])
                             or para_data_br(pos.get('openedAt'))),
        'Candidate Full Name': talent.get('name') or jt_talent.get('name') or '',
        'Candidate e-mail': talent.get('email') or jt_talent.get('email') or '',
        'Nome completo': talent.get('name') or jt_talent.get('name') or '',    # colunas do bloco pessoal, iguais às de cima
        'E-mail': talent.get('email') or jt_talent.get('email') or '',
        'Candidate ID (ATS)': talent_id or '',
        'Attempt Date': hoje,
        'Linkedin or CV Link:': f'https://www.linkedin.com/in/{user}' if user else '',
        'Expected Gross Monthly Salary': para_numero(salario) if salario is not None else '',
        'CPF Candidate': re.sub(r'\D', '', str(doc or '')),
    }

    # fontes diretas (talento, formulários e diversidade) entram antes da busca por nome
    diretos = {"Candidate's Current Position": talent.get('headline') or '',
               "Candidate's Current Company": talent.get('company') or ''}
    # sem formulário, a nacionalidade que o card mostra é o país do currículo (o formulário, abaixo, vale mais)
    pais = (((jt.get('structuredResume') or {}).get('location') or {}).get('country')
            or (((jt_talent.get('structuredResume') or {}).get('location')) or {}).get('country') or '')
    if str(pais).strip():
        diretos['Nationality'] = pais
    diretos.update(campos_da_diversidade(talent))
    diretos.update(campos_dos_formularios(forms))              # o formulário de inscrição vale mais que o cadastro do talento
    for rotulo, v in diretos.items():
        if str(v).strip() != '':
            linha[rotulo] = ajustar_valor(rotulo, v, hris)

    # prioridade: card do candidato > vaga > requisição (o primeiro que casar vence)
    todos = []
    coletar_campos(jt, 'card', todos)
    coletar_campos(talent, 'card', todos)
    coletar_campos(job, 'vaga', todos)
    coletar_campos(req, 'requisição', todos)
    # o e-mail do recrutador de apoio (tem coluna própria) e o do sourcer não podem passar por "recrutador responsável"
    todos = [c for c in todos if normalizar(c['nome']) not in ('e mail do recrutador de apoio', 'e mail do sourcer responsavel', 'substituicao', 'quem sao')]   # os dois últimos são lidos direto, mais abaixo

    usados = set()
    for rotulo in CAMPOS_POR_NOME:
        if linha.get(rotulo) not in (None, ''):
            continue
        ach = achar_campo(todos, rotulo)
        if not ach:
            continue
        v = ajustar_valor(rotulo, ach['valor'], hris)
        if rotulo == 'Start Date':
            v = para_data_br(str(v)[:10] if re.match(r'^\d{4}-\d{2}-\d{2}T', str(v)) else v)    # só o dia: evita o deslocamento de fuso
        elif rotulo == 'Expected Gross Monthly Salary':
            v = para_numero(v)
        linha[rotulo] = v
        usados.add(ach['nome'])

    lider = str(linha.get('Reports to (learder e-mail)') or '').strip()
    if lider and '@' not in lider:
        # a requisição trouxe o NOME do líder, não o e-mail: o nome vai para a coluna certa e o e-mail vem dos usuários do Inhire
        linha["Leader's Name"] = linha.get("Leader's Name") or lider
        linha['Reports to (learder e-mail)'] = hris.email(lider)
    elif not linha.get("Leader's Name") and lider:
        # fora da lista de usuários: o nome sai do e-mail (nome.sobrenome@ -> Nome Sobrenome)
        linha["Leader's Name"] = hris.nome(lider) or lider.split('@')[0].replace('.', ' ').replace('_', ' ').title()

    # regras do processo: 1ª tentativa sempre; Reason to Hire vem do "Motivo da contratação" da requisição ('N/A' se
    # faltar); o HC Type é o tipo da posição (New Headcount/Replacement); os e-mails dos recrutadores completam as colunas de recrutador
    linha['Offer attempt'] = '1st Attempt'
    linha['KYE Status'] = 'Validated [Ok to GO]'     # regra do processo: sempre validado
    # canal (valores da lista da planilha): indicação (fonte atual do card) ou, sem ela, sempre Hunted by Recruiter
    linha['Recruiting Channel'], nome_sourcer = canal_de_recrutamento(jt, hris)
    if nome_sourcer:
        linha['In case of Vendor or Referral name'] = nome_sourcer
    if str(linha.get('Diversity Pool') or '').strip() in ('', 'N/A'):
        linha['Diversity Pool'] = 'Não se aplica'      # sem pool no Inhire: valor da lista da planilha
    for col in ('Declared Gender', 'Declared Sex Orientation'):    # listas fechadas da Offer: sem resposta, "Prefiro não responder"
        if str(linha.get(col) or '').strip() in ('', 'N/A'):
            linha[col] = 'Prefiro não responder'
    razao = str(campo_req('Motivo da contratação') or linha.get('Reason to Hire') or '').strip() or 'N/A'
    linha['Reason to Hire'] = razao                  # texto corrido com o motivo da contratação
    # quem está sendo substituído: só o nome, do campo "Substituição" da requisição (às vezes ele guarda só o tipo, "Replacement": aí não vale)
    sub = str(campo_req('Substituição') or '').strip()
    if sub and normalizar(sub) not in TIPOS_DE_VAGA:
        linha['Who is the person to be replaced?'] = ajustar_valor('Who is the person to be replaced?', sub, hris)
    # HC Type: com nome em "Substituição" é Replacement; sem nome, New Headcount (o tipo da posição no Inhire não é usado)
    linha['HC Type'] = 'Replacement' if linha.get('Who is the person to be replaced?') else 'New Headcount'
    quem = str(campo_req('Quem são?') or '').strip()      # "o profissional já tem pares contratados? quem são" = coluna Peers
    if quem:
        linha['Peers'] = quem    # recrutador responsável: o da requisição; sem requisição, o recrutador da própria vaga (id -> e-mail dos usuários do Inhire)
    resp = (str(linha.get('Recruiter Responsible e-mail') or '').strip()
            or hris.email(req.get('responsibleRecruiterName') or '')
            or hris.email_por_id(job.get('recruiterId')))
    linha['Recruiter Responsible e-mail'] = linha['Recrutador responsável (e-mail)'] = resp
    linha['E-mail de outro recrutador (se conduziu a vaga)'] = next(
        (str(c.get('value') or '').strip().lower() for c in job.get('customFields') or []
         if c.get('name') == 'E-mail do Recrutador de apoio'), '')

    linha.update(dados_pessoais(jt, talent, forms))
    for col in ('Gênero', 'Raça/etnia'):                     # colunas do bloco pessoal: sem resposta, "Prefiro não responder"
        if str(linha.get(col) or '').strip() in ('', 'N/A'):
            linha[col] = 'Prefiro não responder'
    if str(linha.get('Nationality') or '').strip() in ('', 'N/A'):
        linha['Nationality'] = 'Brazilian'                  # sem resposta: quem é de outro país costuma preencher
    if str(linha.get('PCD') or '').strip() in ('', 'N/A'):
        linha['PCD'] = 'Não se aplica'                       # sem resposta: valor da lista da Offer

    ignorar ={'ticket id', 'ticket url', 'data de inclusao na planilha', 'frontline', 'requester',
               'department', 'cargo adp', 'role id', 'rank', 'hrbp', 'recrutamento interno', 'indicacao',
               'data da atribuicao', 'pipeline', 'fator esforco', 'esforco', 'urgencia', 'complexidade',
               'impacto', 'confianca', 'reach', 'score'}
    sem_destino, vistos = [], set()
    for t in todos:
        n = t['nome']
        if n in usados or n in vistos or normalizar(n) in ignorar:
            continue
        vistos.add(n)
        sem_destino.append(n)
    for col in ("Candidate's Current Position", "Candidate's Current Company"):
        if not str(linha.get(col) or '').strip():
            linha[col] = 'Não informado'          # sem dado no Inhire: a Offer pede este texto
    # o Inhire devolve '>' como '&gt;' (nas localidades, por exemplo): volta ao texto original
    linha = {k: html.unescape(v) if isinstance(v, str) else v for k, v in linha.items()}
    return linha, sem_destino


# ----------------------------------------------------------------------------
# CLIENTE DA API
# ----------------------------------------------------------------------------

class ErroInhire(Exception):
    pass


class InhireClient:
    def __init__(self, tenant, email, password, sessao=None, pausa=0.0):
        self.tenant, self.email, self.password = tenant, email, password
        self.http = sessao or requests.Session()
        self.token = None
        self.token_ate = 0
        self.modo = ['', 'Bearer ']          # tenta o token puro e depois com "Bearer "
        self.pausa = pausa

    def _login(self):
        r = self.http.post(f'{AUTH}/login', json={'email': self.email, 'password': self.password},
                           headers={'X-Tenant': self.tenant}, timeout=30)
        if r.status_code >= 300:
            raise ErroInhire(f'Login no Inhire falhou (HTTP {r.status_code}). Verifique as credenciais da API.')
        corpo = r.json()
        tok = None
        for fonte in (corpo, corpo.get('data'), corpo.get('tokens'), corpo.get('AuthenticationResult')):
            if isinstance(fonte, dict):
                for nome in ('accessToken', 'access_token', 'token', 'idToken', 'jwt'):
                    if isinstance(fonte.get(nome), str) and fonte[nome]:
                        tok = fonte[nome]
                        break
            if tok:
                break
        if not tok:
            raise ErroInhire('Login ok, mas não achei o token na resposta do Inhire.')
        self.token, self.token_ate = tok, time.time() + 50 * 60

    def _token(self):
        if not self.token or time.time() >= self.token_ate:
            self._login()
        return self.token

    def _tentar(self, metodo, caminho, corpo):
        ultimo = None
        for prefixo in list(self.modo):
            for tentativa in range(4):
                r = self.http.request(
                    metodo, f'{API}{caminho}', json=corpo, timeout=60,
                    headers={'Authorization': prefixo + self._token(), 'X-Tenant': self.tenant})
                if r.status_code == 429:
                    time.sleep(min(int(r.headers.get('Retry-After', '1') or 1), 10))
                    continue
                if r.status_code >= 500 and tentativa < 2:
                    time.sleep(2 ** tentativa)
                    continue
                break
            try:
                dados = r.json()
            except ValueError:
                dados = r.text
            ultimo = (r.status_code, dados)
            if r.status_code != 401:
                if self.modo[0] != prefixo:
                    self.modo = [prefixo] + [m for m in self.modo if m != prefixo]
                return ultimo
        return ultimo

    def chamar(self, metodo, caminho, corpo=None):
        """Devolve (status, corpo). Se o token expirou, refaz o login uma vez."""
        status, dados = self._tentar(metodo, caminho, corpo)
        if status == 401:
            self.token = None
            status, dados = self._tentar(metodo, caminho, corpo)
        if self.pausa:
            time.sleep(self.pausa)
        return status, dados


def _lista(resp, chaves):
    if isinstance(resp, list):
        return resp
    if isinstance(resp, dict):
        for k in chaves:
            if isinstance(resp.get(k), list):
                return resp[k]
    return []


def listar_vagas(cli, limite=100, so_abertas=True, max_paginas=500, com_candidatos=False):
    """Pagina POST /jobs/paginated/lean. Cursor: devolvido em startKey, enviado como exclusiveStartKey."""
    vagas, cursor, vistos = [], None, set()
    for _ in range(max_paginas):
        corpo = {'limit': limite}
        if cursor:
            corpo['exclusiveStartKey'] = cursor
        status, resp = cli.chamar('POST', '/jobs/paginated/lean', corpo)
        if status >= 300:
            raise ErroInhire(f'Falha ao listar vagas (HTTP {status}).')
        itens = _lista(resp, ('jobs', 'items', 'data', 'results'))
        for j in itens:
            if so_abertas and isinstance(j, dict) and j.get('status') not in (None, 'open'):
                continue
            if com_candidatos and isinstance(j, dict) and 'activeTalents' in j and not j['activeTalents']:
                continue                      # vaga sem nenhum candidato ativo não tem ninguém em Offer: pula a consulta
            if isinstance(j, dict) and j.get('id') and j['id'] not in vistos:
                vistos.add(j['id'])
                vagas.append(j)
        prox = None
        if isinstance(resp, dict):
            prox = resp.get('startKey') or resp.get('exclusiveStartKey') or resp.get('exclusiveStartkey')
        if not itens or not prox or prox == cursor:
            break
        cursor = prox
    return vagas


def candidaturas_em_offer(cli, job_id, max_paginas=100):
    """Candidaturas ativas da vaga que estão na fase Offer."""
    achados, cursor, chave_cursor = [], None, 'exclusiveStartKey'
    for _ in range(max_paginas):
        corpo = {}
        if cursor:
            corpo[chave_cursor] = cursor
        status, resp = cli.chamar('POST', f'/job-talents/{job_id}/talents/paginated/lean', corpo)
        if status >= 300 or not isinstance(resp, dict):
            raise ErroInhire(f'Falha ao listar candidaturas da vaga {job_id} (HTTP {status}).')
        for it in resp.get('jobTalents') or []:
            stage = it.get('stage') or {}
            fase = (stage.get('phase') or {}).get('type')
            if it.get('status', 'active') == 'active' and (fase == 'offer' or stage.get('type') == 'inOffer'):
                achados.append(it)
        prox = resp.get('exclusiveStartKey') or resp.get('exclusiveStartkey')
        if resp.get('exclusiveStartkey') and not resp.get('exclusiveStartKey'):
            chave_cursor = 'exclusiveStartkey'
        if not prox or prox == cursor:
            break
        cursor = prox
    return achados


# ----------------------------------------------------------------------------
# SCORECARD (entrevistas): uma letra por etapa de entrevista
# ----------------------------------------------------------------------------

# Nota média (1 a 5) -> opção da lista da aba Offer. Vale o primeiro limite que a nota NÃO atinge:
# abaixo de 1 = C-, abaixo de 3 = C, abaixo de 3,5 = B, abaixo de 4 = B+, abaixo de 4,5 = A, de 4,5 até 5 = A+.
INTERVIEW_FAIXAS = [(1, 'C- (To Reject with Red Flag)'), (3, 'C (To Reject)'), (3.5, 'B (Borderline Hire)'),
                    (4, 'B+ (Decent Hire)'), (4.5, 'A (Strong Hire)')]
INTERVIEW_TOPO = 'A+ (Must Hire)'


def interview_score(nota):
    """Nota média -> opção da lista (vazio se não houver nota). A tolerância só absorve ruído de ponto flutuante."""
    if nota is None:
        return ''
    for limite, rotulo in INTERVIEW_FAIXAS:
        if nota < limite - 1e-9:
            return rotulo
    return INTERVIEW_TOPO


def tipo_etapa(nome):
    """Nome da etapa da vaga -> 'hr' | 'hm' | 'final' ('' se não for etapa de entrevista conhecida)."""
    n = normalizar(nome)
    palavras = set(n.split())
    if 'final' in palavras:
        return 'final'
    if 'hm' in palavras or 'hiring manager' in n:
        return 'hm'
    if 'hr' in palavras:
        return 'hr'
    return ''


def mapa_kits(cli, job_id, job):
    """Kit de entrevista -> tipo de etapa, pela etapa (jobStageId) a que o kit pertence na vaga."""
    status, kits = cli.chamar('GET', f'/forms/scorecards/interviews/job/{job_id}')
    if status == 404 or (status < 300 and kits in (None, '', {})):      # vaga sem kit: a API responde 200 com corpo vazio
        return {}
    if status >= 300 or not isinstance(kits, list):
        raise ErroInhire(f'Kits de entrevista da vaga {job_id} (HTTP {status}).')
    etapas = {e.get('id'): e.get('name') for e in (job.get('stages') or []) if isinstance(e, dict)}
    return {k['id']: tipo_etapa(etapas.get(k.get('jobStageId'), '')) for k in kits if isinstance(k, dict) and k.get('id')}


def avaliacoes(resp, hris=None):
    """Resposta de GET /forms/scorecards/jobTalent/{vaga*talento} -> [(kit, enviado em, nota média, entrevistador)],
    uma por avaliador e kit já enviados. A nota é a média das habilidades (ignora 'não consegui avaliar')."""
    saida = []
    for av in (resp if isinstance(resp, list) else []):
        if not isinstance(av, dict) or av.get('status') == 'ARCHIVED':
            continue
        em_andamento = set(av.get('inProgressKitIds') or [])
        nome = str(av.get('userName') or '').strip()
        if hris:                                   # o entrevistador vai como e-mail; sem e-mail conhecido, fica o nome
            nome = hris.email_por_id(av.get('userId')) or hris.email(nome) or nome
        for ev in av.get('evaluationsSkills') or []:
            kit = ev.get('scorecardInterviewId')
            if kit in em_andamento:
                continue
            notas = [sk['score'] for cat in ev.get('skillCategories') or [] for sk in cat.get('skills') or []
                     if not sk.get('cantEvaluate') and isinstance(sk.get('score'), (int, float))
                     and not isinstance(sk.get('score'), bool)]
            if notas:
                saida.append((kit, str(ev.get('submittedAt') or ''), sum(notas) / len(notas), nome))
    return saida


def _ordem_envio(item):
    return item[0], item[2]                                          # (enviado em, entrevistador)


def resumir_scorecard(resp, tipos_kit, hris=None):
    """Colunas por entrevista: o entrevistador e, ao lado, a letra da nota. Cada etapa usa o próprio kit; dentro do HM,
    a ordem de envio define 1º e 2º HM (a partir da 3ª avaliação de HM, o 2º HM passa a ser a média delas, com todos os
    nomes). Mais de um avaliador na mesma entrevista de HR ou Final: nomes separados por vírgula e nota média.
    Sem avaliação na etapa, as duas colunas ficam vazias."""
    por_tipo = {'hr': [], 'hm': [], 'final': []}
    for kit, enviado, nota, nome in avaliacoes(resp, hris):
        tipo = (tipos_kit or {}).get(kit)
        if tipo in por_tipo:
            por_tipo[tipo].append((enviado, nota, nome))

    def entrevista(itens):
        itens = sorted(itens, key=_ordem_envio)                       # por ordem de envio (empate: pelo nome)
        nomes = []
        for _, _, nome in itens:
            if nome and nome not in nomes:
                nomes.append(nome)
        letra = interview_score(sum(n for _, n, _ in itens) / len(itens)) if itens else ''
        return ', '.join(nomes), letra

    hm = sorted(por_tipo['hm'], key=_ordem_envio)
    pares = {'HR Interview': entrevista(por_tipo['hr']), '1º HM Interview': entrevista(hm[:1]),
             '2º HM Interview (If Any)': entrevista(hm[1:]), 'Final Interview': entrevista(por_tipo['final'])}
    saida = {}
    for coluna, (entrevistadores, letra) in pares.items():
        saida[coluna.replace(' Interview', ' Interviewer')] = entrevistadores
        saida[coluna] = letra
    return saida


# campo do card do candidato -> coluna da planilha (HM do card vale para o 1º HM)
CARD_ENTREVISTAS = {'HR Interview': 'HR Interview', 'HM Interview': '1º HM Interview', '2º HM Interview (If Any)': '2º HM Interview (If Any)',
                    'Final Interview': 'Final Interview', 'HR Interviewer': 'HR Interviewer', '1º HM Interviewer': '1º HM Interviewer',
                    '2º HM Interviewer (If Any)': '2º HM Interviewer (If Any)', 'Final Interviewer': 'Final Interviewer'}

def valor_simples(v):
    """Valor de campo do card como texto: seleção vem como {'label','value'}, caixa de seleção como lista deles (vale o 1º)."""
    if isinstance(v, list):
        v = v[0] if v else ''
    if isinstance(v, dict):
        v = v.get('label') or v.get('value') or ''
    return v


def entrevistas_do_card(jt):
    """Resultado das entrevistas preenchido no card do candidato (notas e entrevistadores). Só entra onde o scorecard não trouxe nada."""
    saida = {}
    for c in (jt or {}).get('customFields') or []:
        col = CARD_ENTREVISTAS.get(c.get('name'))
        v = c.get('value')
        v = valor_simples(v)                                          # a planilha aceita um valor só
        if col and str(v if v is not None else '').strip():
            saida[col] = html.unescape(str(v).strip())
    return saida


def buscar_scorecard(cli, job_id, talent_id, tipos_kit, hris=None):
    """Colunas de entrevista do candidato. 404 = sem scorecard (vazio); outro erro HTTP levanta ErroInhire."""
    status, resp = cli.chamar('GET', f'/forms/scorecards/jobTalent/{job_id}*{talent_id}')
    if status == 404:
        resp = []
    elif status >= 300:
        raise ErroInhire(f'Scorecard do candidato {talent_id} (HTTP {status}).')
    return resumir_scorecard(resp, tipos_kit, hris)


def letra_coluna(n):
    s = ''
    while n:
        n, r = divmod(n - 1, 26)
        s = chr(65 + r) + s
    return s


def detalhes_candidato(cli, job_id, lean):
    talent_id = lean['talentId']
    s1, jt = cli.chamar('GET', f'/job-talents/{job_id}/talents/{talent_id}')
    s2, talent = cli.chamar('GET', f'/talents/{talent_id}')
    jt = jt if s1 == 200 and isinstance(jt, dict) else lean
    talent = talent if s2 == 200 and isinstance(talent, dict) else (lean.get('talent') or {})
    if not (talent.get('name') or (jt.get('talent') or {}).get('name')):
        # sem nome = API do Inhire fora do ar: pula o candidato (a planilha mantém o que já tem). Sem e-mail é normal (vindo do LinkedIn): vira N/A
        raise ErroInhire(f'Nome do candidato {talent_id} não lido (HTTP {s1}/{s2}).')
    return talent_id, jt, talent


# ============================================================================
# SMART: parte específica (cliente com limite de taxa, Google Sheets via REST, varredura paralela, main)
# ============================================================================

class ErroPlanilha(Exception):
    pass


class ClienteSmart(InhireClient):
    """InhireClient seguro para várias threads, com limite de requisições por segundo."""

    def __init__(self, tenant, email, password, rps=15.0, sessao=None):
        super().__init__(tenant, email, password, sessao=sessao, pausa=0.0)
        self._trava_login = threading.Lock()
        self._trava_taxa = threading.Lock()
        self._proximo = 0.0
        self._intervalo = 1.0 / max(float(rps), 1.0)

    def _token(self):
        with self._trava_login:
            return super()._token()

    def chamar(self, metodo, caminho, corpo=None):
        with self._trava_taxa:
            agora = time.monotonic()
            espera = self._proximo - agora
            self._proximo = max(agora, self._proximo) + self._intervalo
        if espera > 0:
            time.sleep(espera)
        return super().chamar(metodo, caminho, corpo)


# ---------------------------------------------------------------- Google Sheets (service account, stdlib + requests)

def _der(data, pos):
    tag = data[pos]
    ln = data[pos + 1]
    pos += 2
    if ln & 0x80:
        nb = ln & 0x7F
        ln = int.from_bytes(data[pos:pos + nb], "big")
        pos += nb
    return tag, data[pos:pos + ln], pos + ln


def _rsa_key(pem):
    """PEM (PKCS#8 ou PKCS#1) -> (n, d)."""
    b = base64.b64decode("".join(l for l in pem.strip().splitlines() if "-----" not in l))
    _, seq, _ = _der(b, 0)
    if "BEGIN RSA PRIVATE KEY" in pem:
        rsa = seq
    else:
        p = 0
        _, _, p = _der(seq, p)      # version
        _, _, p = _der(seq, p)      # algorithm
        _, octet, _ = _der(seq, p)  # privateKey
        _, rsa, _ = _der(octet, 0)  # RSAPrivateKey
    p, ints = 0, []
    for _ in range(4):              # version, n, e, d
        _, c, p = _der(rsa, p)
        ints.append(int.from_bytes(c, "big"))
    return ints[1], ints[3]


def _rs256(msg, n, d):
    t = bytes.fromhex("3031300d060960864801650304020105000420") + hashlib.sha256(msg).digest()
    k = (n.bit_length() + 7) // 8
    em = b"\x00\x01" + b"\xff" * (k - len(t) - 3) + b"\x00" + t
    return pow(int.from_bytes(em, "big"), d, n).to_bytes(k, "big")


def _b64u(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=")


def _aspas(aba):
    return "'" + str(aba).replace("'", "''") + "'"


class Planilha:
    """Lê e grava a planilha pela API REST do Google Sheets usando a conta de serviço."""

    BASE = "https://sheets.googleapis.com/v4/spreadsheets"

    def __init__(self, sheet_id, sa_json, aba):
        if not sheet_id or not str(sa_json).strip():
            raise ErroPlanilha("Faltam gsheet_id e/ou service_account_json.")
        try:
            self.sa = json.loads(sa_json)
        except ValueError:
            raise ErroPlanilha("service_account_json não é um JSON válido (cole o arquivo inteiro).") from None
        self.sheet_id, self.aba = sheet_id, aba
        self._tok, self._tok_ate = None, 0.0

    # ---- autenticação e chamadas
    def _token(self):
        if self._tok and time.time() < self._tok_ate:
            return self._tok
        agora = int(time.time())
        head = _b64u(json.dumps({"alg": "RS256", "typ": "JWT"}).encode())
        claim = _b64u(json.dumps({"iss": self.sa["client_email"], "scope": "https://www.googleapis.com/auth/spreadsheets",
                                  "aud": "https://oauth2.googleapis.com/token", "iat": agora, "exp": agora + 3300}).encode())
        assinando = head + b"." + claim
        n, d = _rsa_key(self.sa["private_key"])
        jwt = (assinando + b"." + _b64u(_rs256(assinando, n, d))).decode()
        r = requests.post("https://oauth2.googleapis.com/token",
                          data={"grant_type": "urn:ietf:params:oauth:grant-type:jwt-bearer", "assertion": jwt}, timeout=30)
        if not r.ok:
            raise ErroPlanilha(f"token Google -> {r.status_code} {r.text[:200]}")
        self._tok, self._tok_ate = r.json()["access_token"], time.time() + 3000
        return self._tok

    def _call(self, metodo, caminho, **kw):
        url = f"{self.BASE}/{self.sheet_id}{caminho}"
        ultimo = None
        for tentativa in range(4):
            r = requests.request(metodo, url, headers={"Authorization": "Bearer " + self._token()}, timeout=60, **kw)
            if r.status_code in (429, 500, 502, 503, 504) and tentativa < 3:
                time.sleep(2 ** tentativa)
                continue
            ultimo = r
            break
        if not ultimo.ok:
            dica = ""
            if ultimo.status_code in (403, 404):
                dica = f" | confira se a planilha está compartilhada como Editor com {self.sa.get('client_email')}"
            raise ErroPlanilha(f"Sheets {metodo} {caminho[:60]} -> {ultimo.status_code} {ultimo.text[:200]}{dica}")
        return ultimo.json() if ultimo.text else {}

    def titulo(self):
        return self._call("GET", "?fields=properties.title")["properties"]["title"]

    # ---- aba
    def _propriedades(self, aba):
        d = self._call("GET", "?fields=sheets.properties")
        for s in d.get("sheets", []):
            if s["properties"]["title"] == aba:
                return s["properties"]
        return None

    def garantir_aba(self, colunas_min, aba=None):
        """Cria a aba se não existir e amplia as colunas se faltar espaço (planilha nova tem só 26)."""
        aba = aba or self.aba
        p = self._propriedades(aba)
        if p is None:
            self._call("POST", ":batchUpdate", json={"requests": [{"addSheet": {"properties": {
                "title": aba, "gridProperties": {"rowCount": 1000, "columnCount": colunas_min}}}}]})
        elif p.get("gridProperties", {}).get("columnCount", 0) < colunas_min:
            self._call("POST", ":batchUpdate", json={"requests": [{"updateSheetProperties": {
                "properties": {"sheetId": p["sheetId"], "gridProperties": {"columnCount": colunas_min}},
                "fields": "gridProperties.columnCount"}}]})

    # ---- valores
    def ler(self, aba=None, faixa="A1:ZZ"):
        rng = urllib.parse.quote(f"{_aspas(aba or self.aba)}!{faixa}", safe="")
        return self._call("GET", f"/values/{rng}").get("values", [])

    def _escrever(self, dados):
        for i in range(0, len(dados), 200):
            self._call("POST", "/values:batchUpdate", json={"valueInputOption": "RAW", "data": dados[i:i + 200]})

    def _anexar(self, linhas):
        rng = urllib.parse.quote(f"{_aspas(self.aba)}!A1", safe="")
        for i in range(0, len(linhas), 200):
            self._call("POST", f"/values/{rng}:append?valueInputOption=RAW&insertDataOption=INSERT_ROWS",
                       json={"values": linhas[i:i + 200]})

    def hris(self):
        try:
            return Hris(self.ler(ABA_HRIS, "A:B"))
        except ErroPlanilha:
            return Hris()

    # ---- trava entre execuções (SMART, GitHub Actions...): sem ela, duas rodadas que leem a planilha ao mesmo tempo
    # podem criar a mesma linha duas vezes. A trava é uma célula (A1 da aba _lock): quem escreveu por último vence.
    def _travar(self, espera=120):
        self.garantir_aba(2, ABA_TRAVA)
        meu = uuid.uuid4().hex
        limite = time.time() + espera
        while time.time() < limite:
            v = self.ler(ABA_TRAVA, "A1:A1")
            dono, _, desde = str((v[0][0] if v and v[0] else "")).partition("|")
            try:
                viva = bool(dono) and time.time() - float(desde) < TRAVA_VALIDADE
            except ValueError:
                viva = False
            if viva:                                       # outra execução está gravando: espera
                time.sleep(2 + random.random())
                continue
            marca = f"{meu}|{time.time()}"
            self._escrever([{"range": f"{_aspas(ABA_TRAVA)}!A1", "values": [[marca]]}])
            time.sleep(2)                                  # se duas escreveram juntas, só uma marca sobrevive
            if self.ler(ABA_TRAVA, "A1:A1") == [[marca]]:
                return marca
        raise ErroPlanilha("planilha ocupada por outra execução por mais de 2 min: nada foi gravado, a próxima rodada tenta de novo")

    def _destravar(self, marca):
        try:
            if self.ler(ABA_TRAVA, "A1:A1") == [[marca]]:
                self._escrever([{"range": f"{_aspas(ABA_TRAVA)}!A1", "values": [[""]]}])
        except ErroPlanilha:
            pass                                           # a trava expira sozinha em TRAVA_VALIDADE segundos

    def gravar(self, linhas, agora=None):
        """Insere/atualiza as linhas pela Chave, com a planilha travada para outras execuções."""
        marca = self._travar()
        try:
            return self._gravar(linhas, agora)
        finally:
            self._destravar(marca)

    def _gravar(self, linhas, agora=None):
        """Insere/atualiza as linhas pela Chave. Preserva Attempt Date e colunas que não são nossas."""
        agora = agora or datetime.now(BRT).strftime("%d/%m/%Y %H:%M:%S")
        aba = _aspas(self.aba)
        self.garantir_aba(len(COLUNAS) + 2)
        valores = self.ler()
        if not valores:
            self._escrever([{"range": f"{aba}!A1", "values": [COLUNAS]}])
            valores = [list(COLUNAS)]
        cab = list(valores[0])
        faltando = [c for c in COLUNAS if c not in cab]
        if faltando:
            cab += faltando
            self.garantir_aba(len(cab) + 1)
            self._escrever([{"range": f"{aba}!A1", "values": [cab]}])
        idx = {h: i for i, h in enumerate(cab)}

        existentes = {}
        for n, r in enumerate(valores[1:], start=2):
            if len(r) > idx["Chave"] and r[idx["Chave"]]:
                existentes[r[idx["Chave"]]] = (n, r)

        atualizar, novas = [], []
        for linha in linhas:
            linha = dict(linha)
            linha["Atualizado em"] = agora
            antigo = existentes.get(linha["Chave"])
            if antigo and len(antigo[1]) > idx["Attempt Date"] and antigo[1][idx["Attempt Date"]]:
                linha["Attempt Date"] = antigo[1][idx["Attempt Date"]]      # data da 1ª vez que apareceu em Offer
            saida = []
            for i, h in enumerate(cab):
                velho = antigo[1][i] if antigo and len(antigo[1]) > i else ""
                saida.append(valor_da_celula(h, linha, velho))             # preserva a coluna que não é nossa; N/A nunca apaga valor real
            if antigo:
                n = antigo[0]
                atualizar.append({"range": f"{aba}!A{n}:{letra_coluna(len(cab))}{n}", "values": [saida]})
            else:
                novas.append(saida)
        if atualizar:
            self._escrever(atualizar)
        if novas:
            self._anexar(novas)
        return len(atualizar), len(novas)


# ---------------------------------------------------------------- varredura paralela

def sincronizar_paralelo(cli, hris, vagas_ids, email_filtro=None, workers=6, prazo=None):
    """Devolve (linhas, resumo, mensagens). Não toca na planilha. Vaga a vaga em paralelo."""
    linhas = []
    resumo = {"vagas": 0, "candidatos": 0, "erros": 0, "puladas": 0, "sem_destino": set()}
    msgs = []
    cache_req = {}
    trava = threading.Lock()

    def processar(job_id):
        r = {"linhas": [], "vaga": 0, "erros": 0, "sem": set(), "msgs": [], "pulada": False}
        if prazo and time.time() > prazo:
            r["pulada"] = True
            return r
        try:
            cands = candidaturas_em_offer(cli, job_id)
        except ErroInhire as e:
            r["erros"] += 1
            r["msgs"].append(str(e))
            return r
        if email_filtro:
            cands = [c for c in cands if str((c.get("talent") or {}).get("email", "")).strip().lower() == email_filtro]
        if not cands:
            return r
        r["vaga"] = 1
        s, job = cli.chamar("GET", f"/jobs/{job_id}")
        if s != 200 or not isinstance(job, dict):
            r["erros"] += 1
            r["msgs"].append(f"Vaga {job_id} não pôde ser lida (HTTP {s}).")
            return r
        try:
            tipos_kit = mapa_kits(cli, job_id, job)
        except Exception as e:                           # scorecard não pode derrubar a linha do candidato
            r["erros"] += 1
            r["msgs"].append(f"Kits de entrevista da vaga {job_id} não lidos: {type(e).__name__}: {e}")
            tipos_kit = None
        def buscar_req(req_id):
            with trava:
                achou = req_id in cache_req
            if not achou:
                sr, rq = cli.chamar("GET", f"/requisitions/{req_id}")
                with trava:
                    cache_req[req_id] = rq if sr == 200 and isinstance(rq, dict) else {}
            with trava:
                return cache_req[req_id]
        for lean in cands:
            try:
                talent_id, jt, talent = detalhes_candidato(cli, job_id, lean)
                req, aviso = requisicao_do_candidato(job, jt, buscar_req)
                if aviso:
                    r["msgs"].append(f"{aviso} (vaga {job_id}, candidato {talent_id})")
                linha, sem = montar_linha(job, req, jt, talent, talent_id, hris, forms=buscar_forms(cli, job_id, lean["talentId"], talent))
                if tipos_kit is None:                    # kits da vaga não lidos: deixa as colunas como estavam na planilha
                    pass
                elif not tipos_kit:                      # vaga sem kit de entrevista: nada a ler
                    linha.update(resumir_scorecard([], {}))
                else:
                    try:
                        linha.update(buscar_scorecard(cli, job_id, talent_id, tipos_kit, hris))
                    except Exception as e:               # scorecard fora do ar não derruba a linha do candidato
                        r["erros"] += 1
                        r["msgs"].append(f"Scorecard do candidato {talent_id} da vaga {job_id} não lido: {type(e).__name__}: {e}")
                for col, v in entrevistas_do_card(jt).items():    # o card só completa o que o scorecard não trouxe
                    if str(linha.get(col) or '').strip() in ('', 'N/A'):
                        linha[col] = v
                r["linhas"].append(linha)
                r["sem"].update(sem)
            except Exception as e:                       # um candidato com problema não derruba os outros
                r["erros"] += 1
                r["msgs"].append(f"Falha no candidato {lean.get('talentId')} da vaga {job_id}: {type(e).__name__}: {e}")
        return r

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        for r in ex.map(processar, vagas_ids):
            linhas.extend(r["linhas"])
            resumo["vagas"] += r["vaga"]
            resumo["candidatos"] += len(r["linhas"])
            resumo["erros"] += r["erros"]
            resumo["puladas"] += 1 if r["pulada"] else 0
            resumo["sem_destino"].update(r["sem"])
            msgs.extend(r["msgs"])
    return linhas, resumo, msgs


# ---------------------------------------------------------------- entrada do nó

def _s(inp, chave, padrao=""):
    v = inp.get(chave)
    return padrao if v is None or str(v).strip() == "" else str(v).strip()


def _liga(inp, chave, padrao="off"):
    return _s(inp, chave, padrao).lower() in ("on", "1", "true", "sim", "yes")


def main(input):
    inp = {**{k: v for k, v in DEFAULTS.items() if str(v).strip()},
           **{k: v for k, v in (input or {}).items() if v is not None and str(v).strip() != ""}}
    t0 = time.time()
    linhas_log = []

    def out(*a):
        linhas_log.append(" ".join(str(x) for x in a))

    def fim(status):
        return {"summary": "\n".join(linhas_log), "status": status}

    try:
        modo = _s(inp, "mode", "live").lower()
        if modo not in ("live", "dry"):
            raise ValueError(f"mode inválido: {modo!r} (use live ou dry)")
        for k in ("inhire_email", "inhire_password"):
            if not _s(inp, k):
                raise ValueError(f"Falta {k} (preencha no DEFAULTS ou na Input Variable).")
        workers = int(_s(inp, "workers", "16"))
        prazo = t0 + float(_s(inp, "time_budget", "200"))
        cli = ClienteSmart(_s(inp, "inhire_tenant", "shopee"), _s(inp, "inhire_email"), _s(inp, "inhire_password"),
                           rps=float(_s(inp, "rps", "20")))

        planilha = None
        if modo == "live" or _liga(inp, "usar_hris"):
            planilha = Planilha(_s(inp, "gsheet_id"), _s(inp, "service_account_json"), _s(inp, "gsheet_tab", ABA_PADRAO))
        if planilha:                                      # mostra onde vai gravar (ajuda quando a aba/planilha não é a esperada)
            try:
                out(f"Destino: planilha {planilha.titulo()!r} (id {planilha.sheet_id}) | aba {planilha.aba!r}")
            except Exception as e:
                out(f"Destino: planilha id {planilha.sheet_id} | aba {planilha.aba!r} (título não lido: {e})")
        hris = planilha.hris() if (planilha and _liga(inp, "usar_hris")) else hris_do_inhire(cli)   # padrão: usuários do Inhire
        if _s(inp, "service_account_json"):                # lista de sourcers; sem ela o canal sairia errado, então no live não grava
            try:
                hris.sourcers = ler_sourcers(Planilha(_s(inp, "sourcers_sheet_id", SOURCERS_SHEET_ID),
                                                      _s(inp, "service_account_json"), ABA_SOURCERS).ler(ABA_SOURCERS, "A:B"))
                out(f"Sourcers lidos: {len(hris.sourcers)}")
            except ErroPlanilha as e:
                if modo == "live":
                    raise ErroPlanilha(f"Lista de sourcers não lida (nada foi gravado): {e}") from None
                out(f"Aviso: lista de sourcers não lida ({e}); o canal 'Hunted by Sourcer' não será detectado.")

        ids = [j.strip() for j in _s(inp, "job_ids").split(",") if j.strip()]
        if not ids:
            ids = [v["id"] for v in listar_vagas(cli, com_candidatos=True)]
        if planilha and not _s(inp, "job_ids"):           # com o tempo curto, as vagas que já estão na planilha vêm primeiro
            try:
                ja = {str(l[0]).split("*")[0] for l in planilha.ler(faixa="A:A") if l}
                ids.sort(key=lambda i: id_curto(i) not in ja)    # sort estável: o resto mantém a ordem
            except ErroPlanilha:
                pass
        out(f"Vagas a verificar: {len(ids)} | modo: {modo} | workers: {workers} | rps: {_s(inp, 'rps', '20')} | "
            f"tempo máx: {_s(inp, 'time_budget', '200')}s | versão {VERSAO}")

        email = _s(inp, "only_email").lower() or None
        linhas, resumo, msgs = sincronizar_paralelo(cli, hris, ids, email, workers, prazo)
        out(f"Vagas com candidatos em Offer: {resumo['vagas']} | candidatos: {resumo['candidatos']} | "
            f"erros: {resumo['erros']} | puladas por tempo: {resumo['puladas']}")
        for m in msgs[:20]:
            out("  ! " + m)
        if resumo["sem_destino"]:
            out("Campos do Inhire sem destino na aba: " + ", ".join(sorted(resumo["sem_destino"])))

        if modo == "dry":
            out("dry: nada foi gravado na planilha.")
        elif linhas:
            atualizadas, novas = planilha.gravar(linhas)
            out(f"Planilha: {atualizadas} atualizadas, {novas} novas.")
        else:
            out("Nenhum candidato em Offer: nada a gravar.")
        out(f"Tempo: {time.time() - t0:.0f}s")
        return fim("PARCIAL" if (resumo["erros"] or resumo["puladas"]) else "OK")
    except Exception as e:
        out(f"ERRO FATAL: {type(e).__name__}: {e}")
        return fim("ERRO")
