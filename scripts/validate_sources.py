"""Validate the published formalization inventory, not historical research data."""
from pathlib import Path
import json,hashlib,re

ROOT=Path(__file__).resolve().parents[1]
items=json.loads((ROOT/'data/source-provenance.json').read_text(encoding='utf-8'))
modules={x['module']:x['path'] for x in items}
errors=[]
for x in items:
    p=ROOT/x['path']
    if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=x['sha256']:
        errors.append('Source hash mismatch: '+x['path']);continue
    source=p.read_text(encoding='utf-8-sig').replace('\r','')
    for line in re.findall(r'^import\s+([^\n]+)',source,re.M):
        for name in line.split():
            if name.startswith(('Mathlib','Lean','Std','Batteries','Aesop','Qq','Plausible','ImportGraph','Lake')):continue
            if name not in modules:errors.append(f'Missing local import: {x["module"]} -> {name}')
for p in ROOT.rglob('*'):
    if not p.is_file():continue
    parts=p.relative_to(ROOT).parts
    if any(x in parts for x in ['.lake','.git','__pycache__']) or parts[0]=='archive':continue
    if p.suffix.lower() in {'.pdf','.tex','.zip','.gz','.olean','.ilean','.ir','.dll','.exe','.sqlite','.db'}:
        errors.append('Unwanted current-publication artifact: '+p.relative_to(ROOT).as_posix());continue
    t=p.read_text(encoding='utf-8-sig')
    if re.search(r'C:[\\/]Users[\\/]',t):errors.append('Machine path: '+p.relative_to(ROOT).as_posix())
    if re.search(r'-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|\bgh[pousr]_[A-Za-z0-9]{30,}\b',t):
        errors.append('Credential-shaped content: '+p.relative_to(ROOT).as_posix())
if errors:raise SystemExit('\n'.join(errors))
print(f'PASS: {len(items)} source modules match SHA-256; local import closure and publication boundaries checked.')
print('This script does not establish that every paper proposition has a proof.')
