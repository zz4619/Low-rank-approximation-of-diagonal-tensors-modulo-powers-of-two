"""Verify the symmetric trace construction by exact integer arithmetic.

Decimal roots and LLL only *find* witnesses. The checks of the rank-one
formula, divisibility, and squared error use neither roots nor tolerances.
"""
from decimal import Decimal as D, getcontext
from itertools import product
from math import cos, pi, prod
from fractions import Fraction as F
from arithmetic import add, mul, value, solve, reduced_basis


def scale(f, n):
    return [a*n for a in f]


def lin(basis, x):
    out = [0]
    for f, c in zip(basis, x):
        out = add(out, scale(f, c))
    return out


def construct(k, m, q, d=None, save=False):
    # C_j(2 cos u)=2 cos(ju). Polynomial coefficients are low to high.
    C = [[2], [0, 1]]
    for j in range(2, k+1):
        C.append(add([0]+C[-1], scale(C[-2], -1)))
    p = add(scale(C[k], 15), [2, 3 if k % 2 == 0 else 0])
    basis = [[1]]+[scale(f, 15) for f in C[1:k]]
    assert p[0] % 3 and p[0] % 2 == 0 and p[1] % 2 == 1
    assert p[-1] % 9 and all(c % 3 == 0 for c in p[1:])
    H = 15*k**3
    margin = (1800*k**3*H**m - 1).bit_length()
    if d is None:
        d = (k-1)*q + k*margin
    assert d+q >= k*(q+margin)
    M = 1 << (d+q)
    getcontext().prec = (d+q)*32//100+70
    def reduce(f):
        f = f[:] + [0]*max(0, k-len(f))
        while len(f)>k:
            u, rem = divmod(f[-1], 15)
            assert not rem
            for i, a in enumerate(p):
                f[len(f)-k-1+i] -= u*a
            assert f.pop() == 0
        assert all(c % 15 == 0 for c in f[1:])
        return f

    # Trace = sum of the diagonal coefficients of multiplication
    # on the scaled power basis. All products are formed in the explicit order.
    def trace(f):
        return f[0] + sum(reduce([0]*j + scale(f,15))[j]//15 for j in range(1,k))

    r = 0
    for j in range(1, d+q):
        if (value(p, r) >> j) & 1:
            r += 1 << j
    assert value(p, r) % M == 0
    # Form e modulo M using synthetic division, and expand in the short basis.
    e = [0]*k
    e[-1] = 15
    for j in range(k-2, -1, -1):
        e[j] = (p[j+1]+r*e[j+1]) % M
    e = scale(e, 15)
    v = [0]*k
    rem = e[:]
    for j in range(k-1, -1, -1):
        v[j], left = divmod(rem[j], basis[j][-1])
        assert left == 0
        rem = add(rem, scale(basis[j], -v[j]))
    assert not any(rem) and v[-1]==15
    assert trace(e) % M == value(e, r) % M and trace(e) % 2
    for b in basis:
        u = reduce(mul(e, b))
        delta = add(u, scale(e, -value(b, r)))
        assert delta[0]%M == 0 and all(c%(15*M)==0 for c in delta[1:])

    # A normalized last coordinate gives a basis of Z v + M Z^k.
    row = [t*pow(15, -1, M) % M for t in v]
    L = [row]+[[M*int(j==i) for i in range(k)] for j in range(k-1)]
    w = min(reduced_basis(L), key=lambda a:max(map(abs,a)))
    assert any(w) and all((a-w[-1]*b)%M == 0 for a,b in zip(w,row))
    assert max(map(abs,w))**k <= 4**k*M**(k-1)
    lam = lin(basis, w)

    # Newton iteration is only used for finding the nearest lattice vectors.
    dp = [j*c for j,c in enumerate(p)][1:]
    roots = []
    for i in range(k):
        z = D(2*cos(pi*(i+.5)/k))
        for _ in range(25):
            z -= value(p,z)/value(dp,z)
        roots.append(z)
    assert len(set(roots))==k
    S = [[value(b,z) for b in basis] for z in roots]
    vectors = [lin(basis, list(map(round, solve(S, [H*(i==j) for j in range(k)]))))
               for i in range(k)]
    target = [D(1<<d)/H**m/value(lam,z) for z in roots]
    gamma = reduce(mul(lam, lin(basis,list(map(round, solve(S,target))))))
    numer = trace(gamma)
    labels = [value(b,r)%M for b in vectors]
    assert numer and any(labels)
    sqerr = 0
    for word in product(range(k), repeat=m):
        t = gamma
        for i in word:
            t = reduce(mul(t,vectors[i]))
        raw = trace(t)
        rank_one = numer*prod(labels[i] for i in word)
        assert (raw-rank_one) % M == 0
        sqerr += (raw-((1<<d) if len(set(word))==1 else 0))**2
    err2 = F(sqerr, k << (2*d))
    assert err2 <= (F(k+1,k)**(m+1)-1)**2
    assert err2 < F(1,k**2)
    print(f'K={k} m={m} q={q} d={d} entries={k**m} relative_error={float(err2)**.5:.6g}')
    if save:
        import json
        from pathlib import Path
        data = dict(N=k+1, m=m, q=q, d=d, scalar=numer % M, vector=labels+[0])
        Path(__file__).with_name('regenerated.json').write_text(json.dumps(data, indent=2)+'\n')
    return k**m


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Checks require assertions')
    import sys
    if '--generate' in sys.argv:
        construct(7, 3, 512, 3584, save=True)
        raise SystemExit(0)
    cases = [(k,3,7) for k in range(2,10)] + [(3,2,1),(5,4,17),(4,5,9),
                                               (4,3,256,1024)]
    print('Symmetric trace blocks:',sum(construct(*case) for case in cases),'entries')
