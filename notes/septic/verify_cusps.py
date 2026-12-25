"""Exact certificates in note 30. Python 3.9+, SymPy 1.14, without -O.
Use only the two specializations described there. No numerical root finding.
"""
import sympy as sp

x, t, c, d = sp.symbols("x t c d")
a = -2 - 9*t + 3*t**2
b = 5 + 19*t - 18*t**2
P = x**2 + 3*x + 3*(1+t)
Q = x**3 + x**2 + t*x - sp.Rational(1, 3) - 2*t
f = x**7 + a*x**3 + b*x**2 + c*x + d
R = (Q**3 - P*f).expand()
a0, b0, c0, d0 = sp.Poly(R, x).all_coeffs()
h = sp.discriminant(R, x)
e = sp.discriminant(f, x)
U, V = b0**2-3*a0*c0, b0*c0-9*a0*d0
F = 6*x**7 + 2*a*x**3 + b*x**2 - d
S = sp.resultant(a0, b0, c)
T12 = sp.cancel(sp.resultant(U, V, c)/S).as_numer_denom()
assert not T12[1].free_symbols
T12 = T12[0]
T3 = sp.resultant(P, Q, x)
T9 = sp.resultant(F, Q, x)
T = sp.expand(T12*T3)
K7 = sp.cancel(T9.subs(d, 0)/(6*t+1)**2)
assert [sp.degree(q, t) for q in (T12, T3, T9, K7)] == [12, 3, 9, 7]
assert all(not sp.Poly(q, t).LC().free_symbols for q in [T, T9])
assert sp.Poly(U, c).LC() == -9*t and sp.Poly(V, c).LC() == 9*(t+1)
assert sp.gcd(Q.coeff(t), Q.subs(t, 0)) == 1
assert F.subs(x, 0) == -d
assert sp.factor(h.subs(t, -1).coeff(c, 3)) == 500
assert h.subs(t, -sp.Rational(1, 4)).expand().coeff(c, 3) == sp.Rational(343, 128)
Y = sp.Symbol("Y")
for n, m, expected in [
    (2, 12, -864*(Y**3-36*Y**2+432*Y-5184)),
    (3, 15, -108*Y**3*(Y+8)),
]:
    r = sp.Poly(h.subs(c, Y*t**n), t)
    assert r.degree() == m and (r.LC() - expected).expand() == 0
assert sp.discriminant(Y**3-36*Y**2+432*Y-5184, Y) != 0
assert (Y**3-36*Y**2+432*Y-5184).subs(Y, 27) != 0
print("Rational identities OK")

p = 1009
def reduce(q, value, *variables):
    den, r = sp.Poly(q.subs(d, value), *variables, domain="QQ").clear_denoms()
    return sp.Poly(r.as_expr(), *variables, modulus=p)*pow(int(den), -1, p)

def resultant(u, v):
    # Eliminate c first, keeping the calculation over the prime field.
    return sp.Poly(sp.resultant(u.as_expr(), v.as_expr(), c), t, modulus=p)

def coprime(a, b):
    assert a.gcd(b).degree() == 0, a.gcd(b)

def verify(value):
    R1 = lambda q: reduce(q, value, t)
    R2 = lambda q: reduce(q, value, t, c)
    H = R2(h)
    A = resultant(H.diff(t), H.diff(c))
    Z = R1(T)
    assert Z.degree() == 15
    coprime(Z, Z.diff())
    coprime(Z, R1(S)*(R1(t)+1)*(4*R1(t)+1))
    coprime(R1(T3), R1(Q.subs(x, 0)))
    if value == 1:
        E = R2(e)
        D = resultant(E, E.diff(c))
        B = resultant(E, H.diff(t)*E.diff(c)-H.diff(c)*E.diff(t))
        J = B.exquo(D)
        N = R1(T9)
        assert [q.degree() for q in (A, D, B, J, N)] == [48, 116, 205, 89, 9]
        assert [q.gcd(q.diff()).degree() for q in (A, J)] == [15, 9]
        coprime(A, B)
        coprime(J, D)
        coprime(N, D*N.diff())
        print("d=1: degrees 48,116,205,89; gcd degrees 15,9; separations OK")
    else:
        E = R2(sp.discriminant(sp.cancel(f.subs(d, 0)/x), x))
        D = resultant(E, E.diff(c))
        I = resultant(E, H)
        N = R1(K7)
        assert N.degree() == 7
        coprime(Z, A.diff().diff()*I*R1(h.subs(c, 0)))
        coprime(N, N.diff()*R1(6*t+1)*D*A*R1(E.as_expr().subs(c, 0)))
        coprime(N, I.diff().diff().diff())
        print("d=0: 15 + 7 good branches OK")

if __name__ == "__main__":
    verify(1)
    verify(0)
