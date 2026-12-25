"""Exact checks for note 25. Python >= 3.9, SymPy. No network."""
from itertools import combinations
import sympy as sp

x, t = sp.symbols("x t")
f0 = x**7 + 2*x**3 + 3*x**2 + 5*x + 1


def check(q, d, expected):
    R = sp.Poly(q, x, domain=sp.QQ)
    F = sp.Poly(f0, x, domain=sp.QQ)
    h = (F.diff()*R-F*R.diff()).exquo(R.gcd(R.diff()))
    assert h.degree() == expected
    assert h.gcd(h.diff()).degree() == 0
    assert h.gcd(R).degree() == F.gcd(R).degree() == 0
    disc = sp.Poly(sp.discriminant(f0+t*q, x), t)
    assert disc.degree() == expected and disc.gcd(disc.diff()).degree() == 0
    z = (-F * R.invert(h)).rem(h)
    X = sp.Poly(x, x, domain=sp.QQ)
    col = [((z**i)*(X**j)).rem(h) for i in range(d+1) for j in range(3)]
    col.append(((z**(d+1))*R.exquo(X)).rem(h))
    matrix = sp.Matrix([[u.nth(i) for u in col] for i in range(expected)])
    reduced = matrix.applyfunc(lambda y: int(y.p)*pow(int(y.q), -1, 101) % 101)
    for indices in combinations(range(len(col)), expected):
        val = int(reduced[:, indices].det()) % 101
        if val:
            break
    else:
        raise AssertionError("No nonzero maximal minor modulo 101")
    print("Q =", sp.expand(q), "d =", d, "rank =", expected,
          "columns =", tuple(i+1 for i in indices), "det mod 101 =", val)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for m in range(1,4):
        check(x**m, 1, 7)
    check(x*(x+1)*(x+2), 2, 9)

