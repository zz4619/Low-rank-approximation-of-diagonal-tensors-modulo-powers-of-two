"""Polynomial arithmetic, decimal linear algebra and rational lattice reduction."""
from decimal import Decimal as D
from fractions import Fraction as F


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def add(a, b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def value(a, x):
    t = 0
    for y in reversed(a):
        t = t * x + y
    return t



def solve(a, b):
    n = len(a)
    v = [[D(x) for x in row] + [D(t)] for row, t in zip(a, b)]
    for i in range(n):
        j = max(range(i, n), key=lambda j: abs(v[j][i]))
        v[i], v[j] = v[j], v[i]
        s = v[i][i]
        v[i] = [x / s for x in v[i]]
        for j in range(n):
            if i != j:
                v[j] = [x - v[j][i] * y for x, y in zip(v[j], v[i])]
    return [row[-1] for row in v]


def reduced_basis(basis):
    """Use rational LLL to find a short witness. All final checks are exact."""
    n = len(basis)
    mu = [[F(0)] * n for _ in range(n)]
    norms, orthogonal = [], []
    for i in range(n):
        v = list(map(F, basis[i]))
        for j in range(i):
            mu[i][j] = dot(v, orthogonal[j]) / norms[j]
            v = [x - mu[i][j] * y for x, y in zip(v, orthogonal[j])]
        orthogonal.append(v)
        norms.append(dot(v, v))
    i = 1
    while i < n:
        for j in reversed(range(i)):
            u = round(mu[i][j])
            if u:
                basis[i] = [x - u * y for x, y in zip(basis[i], basis[j])]
                for t in range(j):
                    mu[i][t] -= u * mu[j][t]
                mu[i][j] -= u
        v = mu[i][i-1]
        prev, curr = norms[i-1], norms[i]
        combined = curr + v * v * prev
        if combined >= F(3, 4) * prev:
            i += 1
            continue
        basis[i], basis[i-1] = basis[i-1], basis[i]
        for j in range(i-1):
            mu[i][j], mu[i-1][j] = mu[i-1][j], mu[i][j]
        norms[i-1], norms[i] = combined, curr * prev / combined
        mu[i][i-1] = v * prev / combined
        for j in range(i+1, n):
            t = mu[j][i]
            mu[j][i] = mu[j][i-1] - v * t
            mu[j][i-1] = t + mu[i][i-1] * mu[j][i]
        i = max(i - 1, 1)
    return basis
