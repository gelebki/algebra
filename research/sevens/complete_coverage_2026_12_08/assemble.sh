#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'PY'
from pathlib import Path
import hashlib, shutil
parts = sorted(Path('archive').glob('part.*'))
assert [p.name for p in parts] == [f'part.{i:03d}' for i in range(48)], "missing archive part"
tmp = Path('seven_term_complete_coverage.zip.tmp')
with tmp.open('wb') as out:
    for p in parts:
        with p.open('rb') as f:
            shutil.copyfileobj(f, out)
hash_value = hashlib.sha256(tmp.read_bytes()).hexdigest()
assert hash_value == 'c868624bcf51c32b4bb63c8cfafe02148288d5623e0a617dc0f5b10c2ae84040', hash_value
p = Path('seven_term_complete_coverage.zip')
tmp.replace(p)
print(f'{p}  SHA-256 {hash_value}')
PY
