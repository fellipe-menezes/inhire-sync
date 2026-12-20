"""Roda o sync (inhire_sync_smart.py, o mesmo do SMART) para UMA vaga, dentro do GitHub Actions.
Credenciais só por variável de ambiente (secrets do GitHub); nada no código."""
import os
import re
import sys

import inhire_sync_smart as sync

job_id = os.environ.get("JOB_ID", "").strip()
if not re.fullmatch(r"[0-9a-fA-F-]{36}", job_id):
    sys.exit(f"JOB_ID inválido: {job_id!r}")

r = sync.main({
    "job_ids": job_id,
    "inhire_email": os.environ["INHIRE_EMAIL"],
    "inhire_password": os.environ["INHIRE_PASSWORD"],
    "service_account_json": os.environ.get("SERVICE_ACCOUNT_JSON", ""),   # só obrigatório no modo live
    "mode": os.environ.get("MODO_SYNC", "live"),
    "time_budget": "240",
})
print(r["summary"])
if r["status"] == "ERRO":
    sys.exit(1)
