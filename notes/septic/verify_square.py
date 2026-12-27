"""Точные проверки к запискам 43–46. Python 3.9+ и SymPy."""

from itertools import combinations, permutations
from math import comb

from sympy import Matrix, Rational, cancel, diff, discriminant, expand, prod, symbols

labels = tuple(range(7))
triples = list(combinations(labels, 3))


def check_velocities():
    """Формула (4) записки 43 и перенос касательных векторов."""
    t, p, q, dt, dp, dq = symbols("t p q dt dp dq")
    R = (t-p)/(t-q)
    Rprime = diff(R, t)
    delta = sum(diff(R, a)*b for a, b in ((t, dt), (p, dp), (q, dq)))
    assert cancel(delta/Rprime - dt + (t-q)*dp/(p-q) - (t-p)*dq/(p-q)) == 0
    for v, f in zip((1/R, R, R**3),
                    ((t-q)**3/(t-p), (t-p)*(t-q), (t-p)**3/(t-q))):
        assert cancel((p-q)*v/Rprime - f) == 0
    # При w^2=R и l=(t-q)w перенос w, w^3 даёт (t-q)l, (t-p)l.
    assert cancel((p-q)/Rprime - (t-q)**2) == 0
    assert cancel((p-q)*R/Rprime - (t-p)*(t-q)) == 0
    # Пример ненулевого минора для (3), e(p), e(q).
    rows = [[1, i, i*i, i**3, Rational(1, i-8), Rational(1, i-9)]
            for i in labels]
    assert Matrix(rows).rank() == 6
    print("Velocities and a rank-six example: OK")


def check_hessian():
    """Вычисление с формальным 2-струйным набором Q, Q', Q''."""
    x, v, a, b, c = symbols("x v a b c")
    for k in range(3, 7):
        r = 7-k
        # a, b, c обозначают Q(x), Q'(x), Q''(x).
        s = x-v
        f = s**r*a
        df = r*s**(r-1)*a+s**r*b
        ddf = r*(r-1)*s**(r-2)*a + 2*r*s**(r-1)*b+s**r*c
        B = (7*a*c-6*b**2)*s**2+2*r*a*b*s-r*k*a**2
        assert cancel(7*f*ddf-6*df**2-s**(2*r-2)*B) == 0
        assert expand(discriminant(B, v) - 28*r*a**2*(k*a*c-(k-1)*b**2)) == 0
    print("Residual Hessian and discriminant for k=3,...,6: OK")


def even_permutations():
    for g in permutations(labels):
        if sum(g[i] > g[j] for i, j in combinations(labels, 2)) % 2 == 0:
            yield g


def orbit_size(group, marked, small):
    # Знак задаёт неупорядоченную пару групп индексов.
    omitted = {0} if marked else set()
    free = sorted(set(labels)-omitted)
    left, right = free[:small], free[small:]
    return len({(tuple(g[i] for i in omitted),
                 frozenset((frozenset(g[i] for i in left),
                            frozenset(g[i] for i in right))))
                for g in group})


def weight(marked, small, m, rplus=0):
    # В отмеченном случае в точке i=0 значение w_i равно нулю.
    plus = set(range(int(marked), int(marked)+small))
    order = 0
    for T in triples:
        n = len(plus.intersection(T))
        if marked and 0 in T:
            if n == 2:
                order += rplus
            if n == 0:
                order += 2*m-rplus
        elif n in (0, 3):
            order += 2*m
    return order


def check_signs():
    group = list(even_permutations())
    assert len(group) == 2520 and len(triples) == 35
    for s in range(4):
        assert weight(False, s, 1) == (70, 40, 20, 10)[s]
        assert weight(True, s, 1, 1) == (55, 30, 15, 10)[s]
        assert weight(False, s, 1) == 2*(comb(s, 3)+comb(7-s, 3))
        # Более высокие m проверяются в тексте общим неравенством W <= 70m.
        for m in range(1, 21):
            for r in range(1, 2*m):
                w = weight(True, s, m, r)
                expected = (r*weight(False, min(3,s+1), 1)
                            +(2*m-r)*weight(False, s, 1))
                assert 2*w == expected
                assert w <= 70*m
                assert 130*m - 75 - w >= 0
                if s < 2:
                    assert w >= 20*m
    for marked, s, expected_size, expected_cost in [
        (False, 3, 35, 120), (True, 2, 105, 40), (True, 3, 70, 45)
    ]:
        size = orbit_size(group, marked, s)
        assert size == expected_size
        w = weight(marked, s, 1, 1)
        cost = 130-75*int(marked)-w
        assert cost == expected_cost
        gmin = 1 + (size*cost+299)//300
        assert gmin == (12 if marked and s == 3 else 15)
        print(f"marked={marked}, s={s}: orbit {size}, cost {cost}, genus >= {gmin}")
    assert 130*2-35 == 75*3


def check_local_determinant():
    u, t1, t2, t3 = symbols("u t1 t2 t3")
    points = [t1, t2, t3]
    # Коэффициент при delta^2 при трёх совпадающих знаках.
    m = Matrix([[1, t, -1/(2*(t-u))] for t in points])
    vandermonde = prod(b-a for a, b in combinations(points, 2))
    assert cancel(2*m.det()*prod(t-u for t in points) + vandermonde) == 0
    print("Leading coefficient at a diagonal point: OK")


def check_parity():
    """Проверки §§4–7 записки 46."""
    from sympy import Poly, gcd, series
    x, p, q, z, c = symbols("x p q z c")
    f = x*(x**5-1)*(x-1)
    H = 7*f*diff(f, x, 2)-6*diff(f, x)**2
    P = 3*x**8 + 6*x**7 + 9*x**6 + 82*x**5 + 10*x**4 + 7*x**3 + 4*x**2 + x + 3
    assert expand(H+2*(x-1)**2*P) == 0
    P2 = Poly(P, x, modulus=2)
    assert P2.degree() == 8 and gcd(P2, P2.diff()).degree() == 0
    u = (p+q)/2
    t = (q*z**2-p)/(z**2-1)
    A = u+(q-p)*(z+1)/(4*(z-1))
    assert cancel(A-t+(q-p)*(z-1)/(4*(z+1))) == 0
    for ell in (1, 2, 3):
        F = series((x/(1+c*x))**ell, c, 0, 8).removeO()
        for r in range(4, 8):
            assert F.coeff(c, r-ell) == (-1)**(r-ell)*comb(r-1, ell-1)*x**r
    a0, a1, a2, a3 = symbols("a0 a1 a2 a3")
    multiplicities = [comb(7, s)*a for s, a in enumerate((a0, a1, a2, a3))]
    twice_h = sum(multiplicities)
    W = sum(a*weight(False, s, 1) for s, a in enumerate(multiplicities))
    assert expand(2*W-35*twice_h-105*(a0+3*a1+a2-5*a3)) == 0
    assert expand(twice_h.subs(a0, 5*a3-3*a1-a2)-2*(20*a3+2*a1+10*a2)) == 0
    # a3 >= 3 даёт h >= 60 сразу.
    cases = [(5*k-3*i-j, 20*k+2*i+10*j)
             for k in (1, 2) for i in range(5*k//3+1) for j in range(5*k-3*i+1)]
    for h, g in [(min(h for _, h in cases), 16), (min(h for a, h in cases if not a), 33)]:
        assert 1+(3*h+3)//4 == g
    print("Double label, first-order displacement, moment expansion, genera 16 and 33: OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_velocities()
    check_hessian()
    check_local_determinant()
    check_signs()

    check_parity()
