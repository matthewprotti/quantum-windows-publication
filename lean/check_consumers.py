"""After building Quantum, run with lake env python3 -B check_consumers.py.
Each trial uses the same compiled result. The changed statements are expected
to fail type checking. This diagnostic never writes into the project."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json,subprocess
r=Path(__file__).resolve().parent
# The loaded theorem is fixed. Five disposable consumers ask for strictly different signatures.
src=(r/'Audit.lean').read_text()
spec='import Quantum\nopen Quantum Matrix Polynomial\n'+src[src.index('section\nopen Quantum.Frame'):src.index('-- New theorem inventory')]
cases=[
 ('unchanged','__no_change__',''),
 ('remove_one_site','2*m+1 : ℕ','2*m : ℕ'),
 ('reverse_shift','r (z-2*j)','r (z+2*j)'),
 ('change_time','evolve R r (2*k)','evolve R r (2*k+1)'),
 ('allow_an_extra_layer_in_the_hypothesis','evolve R q (2*k)','evolve R q (2*k+1)'),
 ('weaken_to_a_zero_input','(hn : q ≠ 0)','(hn : q = 0)')]
summary={}
with TemporaryDirectory() as td:
    x=Path(td)
    for name,a,b in cases:
        new=spec.replace(a,b)
        if (name!='unchanged')!=(new!=spec):raise ValueError(name)
        p=x/'Test.lean';p.write_text(new)
        proc=subprocess.run(['lean',str(p)],text=True,capture_output=True)
        msg=proc.stdout+proc.stderr
        if (name=='unchanged')!=(proc.returncode==0):raise ValueError(msg)
        if name!='unchanged' and 'mismatch' not in msg.lower():raise ValueError(msg)
        summary[name]=dict(before=a,after=b,exit_code=proc.returncode,interpretation='consumer accepted' if not proc.returncode else 'type mismatch')
        print(name,proc.returncode,flush=True)
for name in ['unchanged']:
    summary[name].pop('before');summary[name].pop('after')
print(json.dumps(summary,indent=2))
saved = json.loads((r/'receipts/consumer_mutations.json').read_text())
if saved['audit_source_sha256'] != sha256((r/'Audit.lean').read_bytes()).hexdigest() or saved['trials'] != summary:
    raise ValueError('Different input or type-checking outcome')
print('PASS: unchanged statement accepted and five changed signatures rejected.')
