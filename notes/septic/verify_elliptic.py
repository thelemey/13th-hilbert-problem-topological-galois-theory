"""Exact finite checks for notes 15–16. Python 3.9+, SymPy 1.14.

This checks polynomial identities, the transversality certificate, the
two discriminants and a rank-three minor. It does not check the geometric
or Hodge-theoretic arguments. Run without the -O flag.
"""
from itertools import combinations_with_replacement
import sympy as sp

x, z, s, t, c, h = sp.symbols("x z s t c h")
a = -2*s**4 - 9*s**2*t + 3*t**2
b = 5*s**5 + 19*s**3*t - 18*s*t**2
Q = x**3 + s*x**2 + t*x - s**3/3 - 2*s*t
P = x**2 + 3*s*x + 3*(t+s**2)
f = x**7 + a*x**3 + b*x**2 + c*x + 1
R = sp.expand(Q**3 - P*f)
A0, B0 = (p.subs({s: 1, t: h}) for p in (a, b))
A, B, C, D = sp.Poly(R, x).all_coeffs()


def covariants(a3, a2, a1, a0):
    r = a3*x**3 + a2*x**2 + a1*x + a0
    H = ((a2**2-3*a3*a1)*x**2 + (a2*a1-9*a3*a0)*x
         + a1**2-3*a2*a0)
    J = 2*H*sp.diff(r, x) - 3*r*sp.diff(H, x)
    disc = (a2**2*a1**2 - 4*a3*a1**3 - 4*a2**3*a0
            - 27*a3**2*a0**2 + 18*a3*a2*a1*a0)
    return r, H, J, disc


_, H, J, delta = covariants(A, B, C, D)


def check_identities():
    assert sp.degree(R, x) == 3 and sp.degree(delta, c) == 4
    assert sp.factor(sp.Poly(delta, c).LC()) == -27*(s**2+t)**2*(s**2+4*t)
    assert sp.resultant(A0, B0, h) == -294
    r, hh, jj, dd = covariants(*sp.symbols("A B C D"))
    assert sp.expand(dd - sp.discriminant(r, x)) == 0
    assert sp.expand(jj**2 - 4*hh**3 + 27*dd*r**2) == 0
    j0 = 73 + 309*h + 144*h**2 + 108*h**3
    jac = a.diff(s)*b.diff(t) - a.diff(t)*b.diff(s)
    assert sp.expand(jac - s**6*j0.subs(h, t/s**2)) == 0
    print("Cubic identity, covariants and Jacobian: OK")
    return j0


def check_slices(j0):
    p = 13
    poly = lambda v: sp.Poly(v, z, modulus=p)
    binary = poly(sp.resultant(j0, B0**4 - z*A0**5, h))
    assert binary.degree() == 3
    assert binary.monic() == poly(z**3 - 6*z**2 + 4*z + 6)
    table = {
        (1, 1, 1): (12, 5), (1, 1, 2): (4, 5),
        (1, 1, 3): (10, 5), (1, 1, 4): (4, 1),
        (1, 2, 2): (1, 2),  (1, 2, 3): (3, 8),
        (2, 2, 1): (9, 12),
    }
    assert {tuple(sorted((m, m, n, l))) for m, n, l in table} == {
        row for row in combinations_with_replacement(range(1, 5), 4)
        if sum(row) <= 7
    }
    for (m, n, l), expected in table.items():
        total = poly(-(n+l*z)*pow(m, -1, p))
        product = (total**2 + poly((n+l*z**2)*pow(m, -1, p)))*pow(2, -1, p)
        S = [poly(2), total]
        for j in range(2, 6):
            S.append(total*S[-1] - product*S[-2])
        power = [m*S[j] + poly(n+l*z**j) for j in range(6)]
        assert power[1].is_zero and power[2].is_zero
        g = power[3].monic()
        assert g.degree() == 3
        U = ((power[4]*(-pow(4, -1, p)))**5).rem(g)
        V = ((power[5]*(-pow(5, -1, p)))**4).rem(g)

        def norm(y):
            cols = [(y*poly(z**i)).rem(g) for i in range(3)]
            mat = sp.Matrix(3, 3, lambda i, j: cols[j].nth(i))
            return int(mat.det()) % p

        result = (norm(32*V + 625*U),
                  norm(V**3 - 6*V**2*U + 4*V*U**2 + 6*U**3))
        print((m, n, l), g.as_expr(), result)
        assert result == expected and all(result)


def check_discriminants():
    # Keep t free while differentiating on the slice s=0.
    d = sp.discriminant(R.subs(s, 0), x)
    e = sp.discriminant(f.subs(s, 0), x)
    trans = d.diff(t)*e.diff(c) - d.diff(c)*e.diff(t)
    d, e, trans = [sp.expand(v.subs(t, 1)) for v in (d, e, trans)]
    assert sp.expand(d + 12*(9*c**4+72*c**3+6*c**2+216*c+1297)) == 0
    assert sp.degree(d, c) == 4 and sp.degree(e, c) == 7
    assert int(sp.resultant(d, d.diff(c), c)) % 13 == 6
    assert int(sp.resultant(d, e, c)) % 13 == 4
    assert int(sp.resultant(e, e.diff(c), c)) % 13 == 4
    assert sp.gcd(e, trans) == 1
    assert int(e.subs(c, 8)) % 13 == 0 and int(trans.subs(c, 8)) % 13 == 10
    print("Discriminants and horizontal branching: OK")


def check_rank():
    p = 13
    special = {s: 0, t: 1, c: 0}
    poly = lambda u: sp.Poly(u.subs(special), x, modulus=p)
    F, q, hh, jj, fx = [poly(u) for u in (f, Q, H, J, f.diff(x))]
    d = int(delta.subs(special)) % p
    assert d == 10 and F.gcd(fx*jj*q).degree() == 0
    inverse = (fx*jj).invert(F)
    rows = []
    for y in (s, t, c):
        def N(u):
            return poly(u.diff(y))*fx - poly(u.diff(x))*poly(f.diff(y))
        dy = delta.diff(y).subs(special)
        assert dy.is_Integer
        coeff = int(dy)*pow(3*d, -1, p)
        num = q*N(H) - 2*hh*N(Q) - hh*q*fx*coeff
        reduced = (num*inverse).rem(F)
        rows.append([int(reduced.nth(i)) % p for i in range(1, 4)])
    assert rows == [[1, 5, 7], [6, 4, 8], [5, 2, 11]]
    assert int(sp.Matrix(rows).det()) % p == 11
    print("Rank modulo constants: 3, determinant 11 mod 13")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked.")
    check_slices(check_identities())
    check_discriminants()
    check_rank()
