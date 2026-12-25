"""Точные проверки к записке 23. Python >= 3.9, SymPy, verify.py рядом."""

from itertools import combinations
from math import comb
from fractions import Fraction
import sympy as sp

from verify import K, chars, inner, names


def check_representations():
    cycles = [(1,)*7, (2,2,1,1,1), (3,1,1,1,1), (3,3,1),
              (4,2,1), (5,1,1), (3,2,2), (7,), (7,)]
    def fixed(k, lengths):
        return sum(ell for ell in lengths if k % ell == 0) - 1
    def subsets(j, lengths):
        return sum(sum(group) == j
                   for k in range(j+1) for group in combinations(lengths, k))
    def decompose(chi, expected):
        m = [inner([K(Fraction(value)) for value in chi], row) for row in chars]
        assert all(mult == int(name in expected) for name, mult in zip(names, m))
        print(chi, "=", " + ".join(expected))

    canonical = []
    for lengths in cycles:
        t, u, v = (fixed(k, lengths) for k in (1, 2, 3))
        num = t**3 + 3*t*u + 2*v
        assert num % 6 == 0
        canonical.append(num//6 - t - 1)
    assert canonical == [49, 5, 7, 1, -1, -1, -1, 0, 0]
    decompose(canonical, ["6", "14a", "14b", "15"])
    decompose([subsets(2,c) for c in cycles], ["1", "6", "14a"])
    decompose([subsets(3,c) for c in cycles], ["1", "6", "14a", "14b"])
    assert comb(7,3) - comb(7,2) == 14
    x,y,z,w = sp.symbols("x y z w")
    def pair(x,y):
        return x*y*(x+y) + 2*(x**3+y**3)/sp.Integer(5)
    delta = pair(x,z) - pair(x,w) - pair(y,z) + pair(y,w)
    assert sp.expand(delta-(x-y)*(z-w)*(x+y+z+w)) == 0


def check_cubics():
    t,u,b = sp.symbols("t u b")
    f = t**7 + t**2 + 1
    assert sp.discriminant(f, t) != 0
    A = 6*f.diff(t)**2 - 7*f*f.diff(t,2)
    assert sp.degree(A,t) == 7 and sp.discriminant(A,t) != 0
    print("Möbius test polynomial:", sp.expand(A))
    # Шестёрка совпадающих координат после аффинной замены.
    r,h = sp.symbols("r h")
    v2 = 2*r*h + h**2 - h**2/7
    v3 = 3*r**2*h + 3*r*h**2 + h**3 - 3*h*(2*r*h+h**2)/7 + 2*h**3/49
    assert sp.expand(v2.subs(h,-7*r/3)) == 0
    assert sp.expand(v3.subs(h,-7*r/3) + 28*r**3/9) == 0
    # След можно вычислить прямо по матрице умножения на t.
    T = sp.zeros(7)
    for i in range(6):
        T[i+1,i] = 1
    T[0,6] = T[2,6] = -1
    sums = [(T**j).trace() for j in range(19)]
    def trace(g):
        return sp.expand(sum(a*sums[i] for (i,),a in sp.Poly(g,t).terms()))
    z = t**6 - 7*t**4/5 + u*(t**5 - 7*t**3/5 + sp.Rational(5,7))
    assert all(trace(z*t**i) == 0 for i in range(3))
    norm = trace(z**2)
    assert sp.expand(norm - (10*u**2/7-686*u/25-2)) == 0
    assert sp.discriminant(norm,u) != 0
    Q = trace(t*(b*t**2+z)**2)
    R = trace((b*t**2+z)**3)
    assert Q.coeff(b,2) == -5
    resultant = sp.resultant(Q,R,b)
    assert sp.degree(sp.gcd(norm,resultant),u) == 0
    print("Two isotropic extensions:", norm)
    print("Q =",Q)
    print("R =",R)
    print("Both plane cubics have no second singular point.")


def check_bounds():
    def minimum(c,d):
        m = 3*c
        while d >= 3*2**(m-c-2):
            m += 1
        return m
    assert minimum(1,24) == minimum(2,12) == 7
    assert minimum(2,5) == 6 and minimum(3,5) == 9
    assert 49*7 == 343 and (6+14)*6 + (14+15)*9 == 381
    print("Bounds: 343, 381.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are checked.")
    check_representations()
    check_cubics()
    check_bounds()
