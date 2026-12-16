#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Optional local Lake path overrides for an existing, matching source cache.
opts=()
if [[ -n "${PINNED_OVERRIDE:-}" ]]; then opts=("--packages=$PINNED_OVERRIDE"); fi
output=$(mktemp -d)
echo "New receipts in $output"
lean --version
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
import re
for line in (l for f in Path('receipts').glob('*.sha256') if f.name!='source_archives.sha256' for l in f.read_text().splitlines()):
    h,p=line.split()
    if sha256(Path(p).read_bytes()).hexdigest()!=h:raise ValueError(p)
for p in [*Path("Quantum").glob("*.lean"),*Path(".").glob("*.lean")]:
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b|\+native',p.read_text()):
        raise ValueError(p)
print("Frozen source hashes and proof-source scan passed.")
PY
lake "${opts[@]}" build Quantum
export LEAN_PATH="$(lake "${opts[@]}" env printenv LEAN_PATH)"
lean -o .lake/build/lib/lean/Contract.olean Contract.lean
lean Freeze.lean > "$output/freeze_after.txt"
cmp receipts/contract.txt "$output/freeze_after.txt"
for spec in FrameSpec ChainSpec PhysicalSpec; do
    file=$(echo "${spec%Spec}" | tr '[:upper:]' '[:lower:]')
    lean "$spec.lean" > "$output/$file.txt"
    cmp "receipts/$file.txt" "$output/$file.txt"
done
lean Audit.lean > "$output/axioms.log"
lean Controls.lean
python3 - "$output/axioms.log" <<'PY'
from pathlib import Path
import re,sys
paths=list(Path('Quantum').glob('*.lean'))
expected={('Quantum.Frame.' if 'namespace Quantum.Frame' in p.read_text() else 'Quantum.')+n for p in paths for n in re.findall(r'^theorem (\S+)',p.read_text(),re.M)}
checked={}
for row in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",row)
    if not m:raise ValueError(row)
    used=set(m.group(2).split(', '))
    if not used <= {'propext','Quot.sound','Classical.choice'}:raise ValueError(row)
    checked[m.group(1)]=sorted(used)
if set(checked)!=expected or len(expected)!=125:raise ValueError(expected ^ set(checked))
print(f"{len(checked)} theorem audits and explicit type comparisons passed.")
PY
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Run one leaf at a time so replay does not retain 28 simultaneous import environments.
if [[ "${FULL_FRESH:-0}" = 1 ]]; then
    leanchecker --fresh -v Quantum 2>&1 | tee "$output/fresh.log"
    echo 'Root and all imports replayed into an empty kernel environment.'
fi
for source in Quantum/*.lean; do
    name="${source#Quantum/}"
    leanchecker -v "Quantum.${name%.lean}"
done 2>&1 | tee "$output/modules.log"
echo 'All project proof modules replayed.'
