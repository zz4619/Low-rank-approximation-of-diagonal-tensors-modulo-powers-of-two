"""Standalone rank-one witness. No floating-point operations in any checks."""
import json
from pathlib import Path
from itertools import product
from math import prod
from fractions import Fraction

if not __debug__:
    raise SystemExit('Checks require assertions')
data = json.loads(Path(__file__).with_name('boundary.json').read_text())
N, m, q, d, a, v = [data[k] for k in ('N','m','q','d','scalar','vector')]
assert (N,m,q,d)==(8,3,512,3584) and len(v)==N
assert q+d==N*q and a and any(v) and v[-1]==0
M = 1 << (q+d)
s, count, removed = 0, 0, 0
for word in product(range(N),repeat=m):
    Rnum = a*prod(v[i] for i in word)
    Ynum = (1<<d)*int(len(set(word))==1)
    Lnum = (Ynum-Rnum+M//2)%M-M//2
    Gnum = Ynum-Rnum-Lnum
    assert Gnum%M==0 and abs(Lnum)<=1<<d
    s += Lnum*Lnum
    count += 1
    removed += Gnum!=0
lost = 1<<(2*d)
block = Fraction(s-lost,(N-1)*lost)
total = Fraction(s,N*lost)
assert 0 <= block < Fraction(15,1000)**2
assert Fraction(1,8) <= total < Fraction(354,1000)**2
print('Boundary Γ=1, N=8, q=512, d=3584; verified',count,'entries;',removed,'nonzero G')
print('Relative Frobenius error: block %.9g, full %.9g' % (float(block)**.5,float(total)**.5))
