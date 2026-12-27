"""Проверки к запискам 40–42. Python 3.9+, SymPy. Запуск без -O."""

from math import gcd

from sympy import Matrix, Poly, cancel, symbols, zeros


def check_pencil():
    """Записка 41, §12. Единственная специализация — a=b=0."""
    x, c, t = symbols("x c t")
    f = Poly(x**7 + c*x + 1, x, domain="ZZ[c]")
    y = x**4 + x**3 + 1
    cols = []
    for i in range(3):
        for j in range(3):
            r = Poly(x**i * y**j, x, domain="ZZ[c]").rem(f)
            cols.append([r.nth(k) for k in range(7)])
    matrix = Matrix(cols).T
    minor = matrix[:, :7].det()
    assert minor != 0
    assert matrix.rref()[1] == tuple(range(7))
    u, v = matrix.nullspace()
    assert (u[7], u[8], v[7], v[8]) == (1, 0, 0, 1)
    assert (matrix*(u+t*v)).applyfunc(cancel) == zeros(7, 1)
    pencil = Matrix(3, 3, u) + t*Matrix(3, 3, v)
    p = ((8*c**3 + 44*c**2 - 12*c - 1)*t**3
         + (3*c**3 + 52*c**2 - 26*c + 1)*t**2
         + (22*c**2 - 15*c + 3)*t + 3*c**2 - 3*c + 1)
    assert cancel(c*pencil.det() - p) == 0
    assert Poly(p, t, domain="ZZ[c]").primitive()[0] == 1
    cubic = p.subs(c, 1)
    assert cubic == 39*t**3 + 30*t**2 + 10*t + 1
    assert 39 % 17 and all(int(cubic.subs(t, n)) % 17 for n in range(17))
    assert p.subs({c: 0, t: -1}) == 0
    assert p.diff(t).subs({c: 0, t: -1}) == -2
    print("Pencil, minor =", minor, "| irreducibility data OK")


def check_centering():
    """Линейная формула для центрирования и сдвига трёх производных."""
    d = Matrix(7, 3, symbols("d0:21"))
    h = Matrix(1, 3, symbols("h0:3"))
    mean = sum((d.row(i) for i in range(7)), zeros(1, 3))/7
    first = d[:3, :]
    linear = first.det()
    for i in range(3):
        part = first.copy()
        part[i, :] = mean
        linear -= part.det()
    center = first - Matrix.vstack(mean, mean, mean)
    shift = first + Matrix.vstack(h, h, h)
    correction = Matrix.vstack(h, d.row(1)-d.row(0), d.row(2)-d.row(0))
    assert (linear - center.det()).expand() == 0
    assert (shift.det() - first.det() - correction.det()).expand() == 0
    print("Three-form identities OK")


def check_cross_ratios():
    a, b, c, x = symbols("a b c x")
    p, q, r, s = symbols("p q r s")

    def ratio(u, v, w, z):
        return (z-u)*(v-w)/((z-w)*(v-u))

    def mobius(z):
        return (p*z+q)/(r*z+s)

    raw = ratio(a, b, c, x)
    assert cancel(ratio(*map(mobius, (a, b, c, x))) - raw) == 0
    squared = ratio(a**2, b**2, c**2, x**2)
    assert cancel(squared - raw*(x+a)*(b+c)/((x+c)*(b+a))) == 0
    print("Cross-ratio identities OK")


def check_example():
    # В базисе 1,s,s^2 при s^3=c. Столбцы суть три производные.
    b, c = symbols("b c")
    d = Matrix([[1, 0, 0], [0, 1, b/(3*c)], [0, 0, 2/(3*c)]])
    assert d.det() == 2/(3*c)
    assert gcd(315, 280, 504, 360) == 1
    print("Constant field example and Sylow indices OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_pencil()
    check_centering()
    check_cross_ratios()
    check_example()
