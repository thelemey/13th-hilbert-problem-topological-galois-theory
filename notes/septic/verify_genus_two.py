"""Arithmetic checks for note 28. Python >= 3.9, SymPy."""
import sympy as sp

x, u, r, s = sp.symbols("x u r s")


def check():
    disc = sp.discriminant(x**7 + r*x + s, x)
    assert sp.expand(disc + 7**7*s**6 + 6**6*r**7) == 0
    q = 46656*u**5+170359*u**4+270088*u**3+224322*u**2+96040*u+16807
    assert sp.expand(q*(u+7)**2 + disc.subs({r:u,s:-1-u})) == 0
    assert sp.discriminant(q,u) != 0
    for p, expected in [(11,[5]), (19,[2,3])]:
        reduced = sp.Poly(q, u, modulus=p)
        assert reduced.degree() == 5 and reduced.discriminant() != 0
        _, factors = reduced.factor_list()
        assert all(m==1 for f,m in factors)
        degrees = sorted(f.degree() for f,m in factors)
        assert degrees == expected
        print(p, degrees, [f.as_expr() for f,m in factors])
    assert sp.cancel(-q*(u+7)**2/(1+u)**6 + 7**7 + 6**6*u**7/(1+u)**6) == 0
    assert 1+120*8//2 == 481
    print("Discriminant and quotient identities OK.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
