"""Точный сертификат для пучка (2,2). Достаточно Python 3.9+ без пакетов."""
from itertools import combinations

p = 1009


class Jet:
    """Значение и три первые производные по a,b,c над F_p."""
    def __init__(self, value, da=0, db=0, dc=0):
        self.v = value % p
        self.d = tuple(x % p for x in (da, db, dc))

    def __add__(self, other):
        y = asjet(other)
        return Jet(self.v+y.v, *(a+b for a, b in zip(self.d, y.d)))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, *(-a for a in self.d))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = asjet(other)
        return Jet(self.v*y.v, *(self.v*b + y.v*a for a, b in zip(self.d, y.d)))

    __rmul__ = __mul__

    def inv(self):
        z = pow(self.v, -1, p)
        return Jet(z, *(-a*z*z for a in self.d))

    def __truediv__(self, y):
        return self * asjet(y).inv()

    def __rtruediv__(self, y):
        return self.inv() * y

    def __pow__(self, n):
        assert n >= 0
        z = Jet(1)
        for _ in range(n):
            z = z*self
        return z


def asjet(z):
    return z if isinstance(z, Jet) else Jet(z)


def cross(a, b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def det(rows):
    a, b, c = rows
    return sum(x*y for x, y in zip(a, cross(b, c)))


def matrix(row):
    return [row[i:i+3] for i in (0, 3, 6)]


def kernel(x, t):
    B = [[u**i*v**j for i in range(3) for j in range(3)] for u, v in zip(x, t)]
    for i in range(7):
        k = next(k for k in range(i, 7) if B[k][i].v)
        B[i], B[k] = B[k], B[i]
        B[i] = [u/B[i][i] for u in B[i]]
        for k in range(7):
            if k != i:
                B[k] = [u-B[k][i]*v for u, v in zip(B[k], B[i])]
    return [[-r[i] for r in B]+[Jet(int(i == j)) for j in (7, 8)] for i in (7, 8)]


# Полиномы записаны в порядке возрастания степеней.
def mul(a, b):
    c = [Jet(0)]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] = c[i+j]+u*v
    return c


def sub(a, b):
    assert len(a) == len(b)
    return [u-v for u, v in zip(a, b)]


def value(A, x):
    return sum(u*x**i for i, u in enumerate(A))


def eighth(U, V):
    a, b, c = zip(*matrix(U))
    d, e, f = zip(*matrix(V))
    r = sub(mul(a, f), mul(c, d))
    h = sub(mul(a, e), mul(b, d))
    k = sub(mul(b, f), mul(c, e))
    res = sub(mul(r, r), mul(h, k))
    return -res[7]/res[8]  # сумма исходных семи корней равна нулю


def invariants(M, X):
    u, v, w = zip(*M)
    Q = sub(mul(v, v), [4*b for b in mul(u, w)])
    a, b, c, d, e = Q
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    j = 6912*I**3/(4*I**3-J**2)
    Q0 = value(Q, X)
    Q1 = value([b, 2*c, 3*d, 4*e], X)
    Q2 = value([2*c, 6*d, 12*e], X)
    mu = (4*Q0*Q2-3*Q1**2)**2/(I*Q0**2)
    return j, mu


def pencil_kernel(A):
    # Нормаль к плоскости квадратичных форм, последняя координата равна 1.
    v = cross(A[0], A[1])
    a, b, c = v
    assert (b*b-a*c).v
    return cross((a/c).d, (b/c).d)


def test(ts, verbose=True):
    roots = [i for i in range(p) if (i**7+i**3+i**2+169*i+1) % p == 0]
    assert len(set(ts)) == len(roots) == 7
    x = [Jet(i, *(-i**k*pow(7*i**6+3*i**2+2*i+169, -1, p) for k in (3, 2, 1))) for i in roots]
    U, V = kernel(x, ts)
    X = eighth(U, V)
    assert X.v not in roots
    # Восьмая точка имеет обе координаты конечными в этом примере.
    r, s = ([value(a, X) for a in zip(*matrix(N))] for N in (U, V))
    w = cross(r, s)
    assert w[0].v and (w[1]**2-w[0]*w[2]).v == 0
    assert det(matrix(V)).v
    def member(r):
        return matrix([a+r*b for a, b in zip(U, V)])
    def det0(r):
        return det(matrix([(a.v+r*b.v) % p for a, b in zip(U, V)])) % p
    sol = [r for r in range(p) if not det0(r)]
    assert len(sol) == 3
    js, mus, ks, kr = [], [], [], []
    for r in sol:
        M0 = member(r)
        slope = (det0(r+1)-det0(r-1))*pow(2, -1, p)-det(matrix(V)).v
        lam = Jet(r, *(-d*pow(slope, -1, p) for d in det(M0).d))
        M = member(lam)
        assert det(M).v == 0 and not any(det(M).d)
        j, mu = invariants(M, X)
        # Две первые строки дают проективную координату S(t).
        Z = [(value(M[0], k), value(M[1], k)) for k in ts]
        assert all((a*d-b*c).v for (a, b), (c, d) in combinations(Z, 2))
        js.append(j)
        mus.append(mu)
        ks.append(tuple(i % p for i in pencil_kernel(M)))
        kr.append(tuple(i % p for i in pencil_kernel(list(zip(*M)))))
    assert len(set(a.v for a in js)) == 3
    dj = det([a.d for a in js]) % p
    ds = det(ks) % p
    dr = det(kr) % p
    minors = [[det((js[i].d, js[j].d, m.d)) % p for m in mus]
              for i, j in combinations(range(3), 2)]
    assert ds*dr*dj and all(all(row) for row in minors)
    assert X.v == 404 and sol == [222, 307, 324]
    assert (dj, ds, dr) == (350, 654, 755)
    assert minors == [[645, 660, 506], [792, 104, 39], [79, 771, 469]]
    if verbose:
        print('x, t, x8, lambda:', roots, ts, X.v, sol)
        print('j:', [(j.v, j.d) for j in js])
        print('mu:', [(m.v, m.d) for m in mus])
        print('k_S:', ks, 'k_R:', kr)
        print('det(dj), det(k_S), det(k_R):', dj, ds, dr)
        print('minors (j_i,j_k,mu_l):', minors)


def check_signs():
    """§§5–7 записки 48. Усреднения и варианты размеров 0,1,2,3."""
    from fractions import Fraction
    labels = range(7)
    allsets = []
    for k in range(4):
        rows = [tuple(-1 if i in I else 1 for i in labels)
                for I in combinations(labels, k)]
        allsets.extend(rows)

        def mean(A, i, j):
            return Fraction(sum(s[i]*s[j] for s in A), len(A))

        assert all(mean(rows, i, j) == Fraction((7-2*k)**2-7, 42) != 0
                   for i, j in combinations(labels, 2))
        if k:
            neg = [s for s in rows if s[0] == -1]
            assert mean(neg, 0, 1) == Fraction(-(8-2*k), 6)
            assert mean(neg, 1, 2) == Fraction((8-2*k)**2-6, 30)
            assert mean(neg, 0, 1) != mean(neg, 1, 2)
    assert len(allsets) == 64
    for i, j in combinations(labels, 2):
        for a, b in combinations(labels, 2):
            assert sum(s[i]*s[j]*s[a]*s[b] for s in allsets) == 64*int((i, j) == (a, b))
    print("64 signs: averages, conditional averages, orthogonality OK")


def check_line():
    """Линейная проверка в расщеплённых координатах над Q на трёх примерах.
    Числа задают значения в точке и пространства первых производных.
    Эти тесты сами по себе не утверждают существования глобальной башни.
    """
    from fractions import Fraction
    from collections import Counter

    def eliminate(columns):
        m = [list(row) for row in zip(*columns)]
        pivots = []
        for j in range(len(columns)):
            i = len(pivots)
            k = next((k for k in range(i, 7) if m[k][j]), None)
            if k is None:
                continue
            m[i], m[k] = m[k], m[i]
            m[i] = [x/m[i][j] for x in m[i]]
            for k in range(7):
                if k != i and m[k][j]:
                    m[k] = [v-m[k][j]*w for v, w in zip(m[k], m[i])]
            pivots.append(j)
        return m, pivots

    def rank(cols):
        return len(eliminate(cols)[1])

    T = [Fraction(i) for i in range(1, 8)]
    Z = [t*t for t in T]
    cases = [([0, 3, 4, 7], (0, 0, 64)),
             ([0, 1, 4, 7], (0, 1, 63)),
             ([0, 1, -1, 4], (1, 7, 56))]
    for exps, expected in cases:
        W = [[t**k for t in T] for k in exps]
        assert rank(W) == 4 and rank(W+[Z, [1/z for z in Z]]) == 6
        C = W+[[-z*v for z, v in zip(Z, col)] for col in W]
        m, pivots = eliminate(C)
        assert len(pivots) == 7
        j = next(j for j in range(8) if j not in pivots)
        vec = [Fraction(0)]*8
        vec[j] = Fraction(1)
        for i, k in enumerate(pivots):
            vec[k] = -m[i][j]
        h = [sum(col[i]*v for col, v in zip(W, vec)) for i in range(7)]
        assert any(h)
        quotients = {u*u/z for u, z in zip(h, Z)}
        assert (len(quotients) == 1) == bool(expected[0])
        counts = Counter()
        for k in range(4):
            for I in combinations(range(7), k):
                U = [(-t if i in I else t) for i, t in enumerate(T)]
                counts[rank(W+[U, [1/u for u in U]])-3] += 1
        assert tuple(counts[i] for i in (1, 2, 3)) == expected
        print("ranks:", expected, "square on the line:", len(quotients) == 1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    test([45, 2, 52, 66, 42, 51, 68])
    check_signs()
    check_line()
