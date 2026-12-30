"""Exact modular certificates for note 63. Python 3.9+, no dependencies.

The three coordinates (u,v,w) represent x^4+u*x^3+v*x^2+w*x+4*a/7.
Trace equations use Newton sums. Polynomial lists in the univariate
arithmetic below are in ascending order, with [] for zero.
"""
from math import comb


def mons(n):
    return [(i, j, d-i-j) for d in range(n, -1, -1)
            for i in range(d+1) for j in range(d-i+1)]


MON = mons(7)
POS = {m: j for j, m in enumerate(MON)}


def equations(a, b, c, mod):
    s = [7, 0, 0, 0, -4*a, -5*b, -6*c, -7]
    for j in range(8, 17):
        s.append((-a*s[j-4]-b*s[j-5]-c*s[j-6]-s[j-7]) % mod)
    r = 4*a*pow(7, -1, mod) % mod
    for d in (2, 3, 4):
        eq = {}
        for i, j, k in mons(d):
            m = d-i-j-k
            coeff = comb(d, i)*comb(d-i, j)*comb(d-i-j, k)
            t = sum(comb(m, l)*r**(m-l)*s[3*i+2*j+k+4*l]
                    for l in range(m+1))
            eq[i, j, k] = coeff*t % mod
        yield d, eq


def mul_u(a, b, c, p, mod):
    rows = []
    for d, eq in equations(a, b, c, mod):
        for i, j, k in mons(7-d):
            row = [0]*len(MON)
            for (s, t, u), coeff in eq.items():
                row[POS[i+s, j+t, k+u]] = coeff
            rows.append(row)
    assert (len(rows), len(MON)) == (111, 120)
    pivots, free = [], []
    for col in range(len(MON)):
        r = len(pivots)
        i = next((i for i in range(r, len(rows)) if rows[i][col] % p), None)
        if i is None:
            free.append(col)
            continue
        rows[r], rows[i] = rows[i], rows[r]
        t = pow(rows[r][col], -1, mod)
        pivot = rows[r] = [v*t % mod for v in rows[r]]
        for j, row in enumerate(rows):
            if j != r and row[col]:
                t = row[col]
                rows[j] = [(x-t*y) % mod for x, y in zip(row, pivot)]
        pivots.append(col)
    assert len(pivots) == 96 and len(free) == 24
    assert max(sum(MON[j]) for j in free) <= 6
    assert all(not any(row) for row in rows[len(pivots):])
    # In the quotient, each free monomial is a basis element.
    R = {j: [int(k == j) for k in free] for j in free}
    for i, j in enumerate(pivots):
        R[j] = [-rows[i][k] % mod for k in free]
    return [R[POS[MON[j][0]+1, MON[j][1], MON[j][2]]] for j in free]


def charpoly(a, b, c, p, mod):
    # Faddeev-LeVerrier, using only units 1,...,24 modulo p or p^2.
    A = mul_u(a, b, c, p, mod)
    B = [[int(i == j) for j in range(24)] for i in range(24)]
    coeffs = [1]
    for i in range(1, 25):
        cols = list(zip(*B))
        B = [[sum(x*y for x, y in zip(row, col)) % mod for col in cols]
             for row in A]
        v = -sum(B[j][j] for j in range(24))*pow(i, -1, mod) % mod
        for j in range(24):
            B[j][j] = (B[j][j]+v) % mod
        coeffs.append(v)
    assert not any(any(row) for row in B)
    return coeffs[::-1]


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def rem(f, g, p):
    r = trim(f[:])
    t = pow(g[-1], -1, p)
    while len(r) >= len(g):
        v = r[-1]*t % p
        for j in range(-len(g), 0):
            r[j] = (r[j]-v*g[j]) % p
        trim(r)
    return r


def gcd(f, g, p):
    while g:
        f, g = g, rem(f, g, p)
    return [z*pow(f[-1], -1, p) % p for z in f]


def diff(f, p):
    return trim([i*v % p for i, v in enumerate(f) if i])


def mul(f, g, h, p):
    a = [0]*(len(f)+len(g))
    for i, v in enumerate(f):
        for j, w in enumerate(g):
            a[i+j] = (a[i+j]+v*w) % p
    return rem(a, h, p)


def power(f, n, h, p):
    a = [1]
    while n:
        if n & 1:
            a = mul(a, f, h, p)
        f = mul(f, f, h, p)
        n //= 2
    return a


def separable_septic(a, b, c, p):
    f = [1, c, b, a, 0, 0, 0, 1]
    assert gcd(f, diff(f, p), p) == [1]


def cycles():
    p = 53
    for a, b, c, degrees in [(1, 2, 5, [1, 23]), (1, 2, 9, [24])]:
        separable_septic(a, b, c, p)
        h = charpoly(a, b, c, p, p)
        assert gcd(h, diff(h, p), p) == [1]
        z = [0, 1]
        for j in range(1, 25):
            z = power(z, p, h, p)
            zm = z+[0]*max(0, 2-len(z))
            zm[1] = (zm[1]-1) % p
            count = len(gcd(h, trim(zm), p))-1
            assert count == sum(d for d in degrees if j % d == 0)
        print("Frobenius", (p, a, b, c), degrees)


def triple():
    p = 29
    a, b, c = 2, 18, 24
    separable_septic(a, b, c, p)
    q = charpoly(a, b, c, p, p*p)
    h = [i % p for i in q]
    g = gcd(h, diff(h, p), p)
    assert g == [28, 28, 16, 1]
    assert gcd(g, diff(g, p), p) == [1]
    assert gcd(g, diff(diff(h, p), p), p) == [1]
    mat = []
    for args in [(a+p, b, c), (a, b+p, c), (a, b, c+p)]:
        Q = charpoly(*args, p, p*p)
        assert all((u-v) % p == 0 for u, v in zip(Q, q))
        d = rem([((u-v)//p) % p for u, v in zip(Q, q)], g, p)
        mat.append(d+[0]*(3-len(d)))
    assert mat == [[7, 15, 0], [18, 22, 3], [1, 15, 8]]
    (i, j, k), (l, m, n), (r, s, t) = mat
    det = (i*(m*t-n*s)-j*(l*t-n*r)+k*(l*s-m*r)) % p
    assert det == 20
    print("Three double points", (p, a, b, c), "g =", g, "det =", det)


if __name__ == "__main__":
    cycles()
    triple()
    print("All checks passed.")

