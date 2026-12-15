"""Produce or compare the Lean literals of the published finite certificate."""
import sys, json
from pathlib import Path
root = Path(__file__).resolve().parents[1]
obj = json.loads((root/'examples'/'boundary.json').read_text())
if [obj[k] for k in ('N','m','q','d')] != [8,3,512,3584] or len(obj['vector'])!=8:
    raise ValueError('Wrong certificate dimensions')
data = ('import Std\n\n/-! Exact nonnegative representatives for the symmetric rank-one tensor.\n'
        'Generated from examples/boundary.json by examples/render_data.py. -/\n'
        'namespace DyadicTrace.Example\n\n'
        'def scalar : Nat := '+str(obj['scalar'])+'\n\n'
        'def coeff : Nat → Nat\n'+''.join(f'  | {i} => {v}\n' for i,v in enumerate(obj['vector']))+
        '  | _ => 0\n\nend DyadicTrace.Example\n')
out = root/'TraceProofs'/'Data.lean'
if '--write' in sys.argv:
    out.write_text(data)
elif out.read_text()!=data:
    raise ValueError('Data.lean and boundary.json do not match')
else:
    print('Lean and JSON witness data agree.')
