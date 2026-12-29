"""Проверки к запискам 54–56. Нужен только Python 3.9+ без флага -O.

Многочлены в F_17[t] представлены кортежами от младших степеней к старшим.
Нулевой многочлен представлен пустым кортежем. В матрицах сначала строка,
затем столбец. Нумерация столбцов степеней X начинается с нуля.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd

P = 17
ONE = (1,)


def cycles(sigma, ordered):
    pairs = (permutations if ordered else combinations)(range(7), 2)
    unused = set(pairs)
    count = 0
    while unused:
        i, j = next(iter(unused))
        count += 1
        while (i, j) in unused:
            unused.remove((i, j))
            i, j = sigma[i], sigma[j]
            if not ordered and i > j:
                i, j = j, i
    return count


def target():
    # Корень 21 редуцируется в 2. Проверяем критические значения и ветвление.
    lam = (pow(3, -1, P) + 2 * 2 * pow(9, -1, P)) % P
    assert (2**2 - 21) % P == 0 and lam == 14
    f = mul(mul((0, 0, 0, 0, 1), (1, P - 2, 1)), (P - lam, 1))
    q = (8, P - 3, 1)
    assert derivative(f) == mul((0, 0, 0, P - 7, 7), q)
    assert remainder(f, q) == (13,)
    assert all((t*t - 3*t + 8) % P for t in range(P))
    branch = [(1, 2, 3, 0, 5, 4, 6), (4, 1, 2, 3, 0, 6, 5)]
    branch.append(tuple(branch[0][i] for i in branch[1]))
    for ordered, expected, genus in [(True, [12, 24, 6], 1),
                                     (False, [7, 13, 3], 0)]:
        counts = [cycles(s, ordered) for s in branch]
        degree = 42 if ordered else 21
        assert counts == expected and 2*genus - 2 == degree - sum(counts)
        print("Ordered" if ordered else "Unordered", "cycles", counts, "genus", genus)

    values = [sum(a * x**i for i, a in enumerate(f)) % P for x in range(P)]
    collisions = sum(n*(n-1) for n in Counter(values).values())
    assert collisions == 16
    ratio = lam * pow(lam - 1, -1, P) % P
    assert pow(ratio, (P - 1)//2, P) == P - 1
    # Ветви над (0,1),(1,0) нерациональны. Добавляем диагональ и бесконечность.
    points = collisions - 2 + sum(gcd(P-1, e) - 1 for e in (4, 2, 7))
    assert points == 18 == P + 1
    print("Values", values, "collisions", collisions, "points", points, "trace", P+1-points)
    assert (80001 - 2250)**2 > 272**2 * 80000


def trim(a):
    end = len(a)
    while end and not a[end-1]:
        end -= 1
    return tuple(a[:end])


def add(a, b, scale=1):
    out = list(a) + [0] * max(0, len(b)-len(a))
    for j, v in enumerate(b):
        out[j] = (out[j] + scale*v) % P
    return trim(out)


def mul(a, b):
    if not a or not b:
        return ()
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return trim([z % P for z in out])


def derivative(a):
    return trim([i*a[i] % P for i in range(1, len(a))])


def remainder(a, b):
    inv = pow(b[-1], -1, P)
    while a and len(a) >= len(b):
        a = add(a, (0,)*(len(a)-len(b)) + b, -a[-1]*inv)
    return a


def squarefree(a):
    b = derivative(a)
    while b:
        a, b = b, remainder(a, b)
    return len(a) == 1


def minors(matrix):
    @lru_cache(None)
    def det(rows, cols):
        if not cols:
            return ONE
        ans = ()
        for pos, index in enumerate(rows):
            v = matrix[index][cols[0]]
            if v:
                cofactor = det(rows[:pos] + rows[pos+1:], cols[1:])
                ans = add(ans, mul(v, cofactor), (-1)**pos)
        return ans
    return det


def power_matrix():
    # Коэффициенты от X^0 до X^6. Вычисляем X^j по модулю P_t.
    t = (0, 1)
    coeff = [ONE, (0, 0, 0, 0, 0, 0, 1), t, t, (), (), ()]
    powers = [[ONE] + [()]*6]
    for _ in range(6*P):
        old = powers[-1]
        up = [()] + old[:6]
        powers.append([add(x, mul(old[6], y), -1) for x, y in zip(up, coeff)])
    # Норма P'_t. Знак дискриминанта не влияет на кратности.
    rng = tuple(range(7))
    norm = [[() for _ in rng] for _ in rng]
    for col in rng:
        for row in rng:
            for k, coef in enumerate(coeff[1:] + [ONE], 1):
                norm[row][col] = add(norm[row][col], mul(coef, powers[col+k-1][row]), k)
    disc = minors(norm)(rng, rng)
    assert len(disc) == 43 and squarefree(disc) and disc[0]
    print("Discriminant degree", len(disc)-1, "squarefree, unramified at 0")
    # Строка и столбец 0 будут отброшены при взятии миноров.
    return [[powers[i*P][j] for i in rng] for j in rng]


def hasse_witt(matrix, r):
    det = minors(matrix)
    basis = [(indices, k) for indices in combinations(range(1, 7), r)
             for k in range(1, sum(indices))]

    def entry(row, col):
        J, ell = row
        I, k = col
        poly = det(J, I)
        n = P*k - ell
        return poly[n] if 0 <= n < len(poly) else 0

    return [[entry(row, col) for col in basis] for row in basis]


def determinant(rows):
    a = [row.copy() for row in rows]
    n = len(a)
    out = 1
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            out = -out
        out = out*a[i][i] % P
        inv = pow(a[i][i], -1, P)
        for k in range(i+1, n):
            scale = inv*a[k][i] % P
            if scale:
                a[k] = [(x-scale*y) % P for x, y in zip(a[k], a[i])]
    return out


def gcd_monic(f, g):
    while g:
        f, g = g, remainder(f, g)
    return tuple(x * pow(f[-1], -1, P) % P for x in f)


def traces_from_cycles():
    # Считаем вклады Фробениуса в двух представлениях S_7.
    # В разветвлённом слое усредняем по инерции порядка два.
    total = [0, 0]
    for t in list(range(P)) + [None]:
        poly = ((0, 1, 0, 0, 0, 0, 0, 1) if t is None else
                (1, pow(t, 6, P), t, t, 0, 0, 0, 1))
        ram = gcd_monic(poly, derivative(poly))
        assert len(ram) in (1, 2)
        double = len(ram) - 1
        if double:
            # Убираем обе совпавшие метки, чтобы считать перестановку остальных.
            root = -ram[0] % P
            for _ in range(2):
                out = [1]
                for a in poly[-2:0:-1]:
                    out.append((a + root*out[-1]) % P)
                assert (poly[0] + root*out[-1]) % P == 0
                poly = tuple(reversed(out))
        n = len(poly)-1
        linear = len(gcd_monic(poly, (0, P-1) + (0,)*(P-2) + (1,))) - 1
        quad = len(gcd_monic(poly, (0, P-1) + (0,)*(P*P-2) + (1,))) - 1
        # Знак перестановки корней равен определителю Фробениуса в алгебре.
        powers = [remainder((0,)*(j*P) + ONE, poly) for j in range(n)]
        sign = determinant([list(r) + [0]*(n-len(r)) for r in powers])
        assert sign in (1, P-1)
        sign = 1 if sign == 1 else -1
        def chi(fixed, squared):
            return ((fixed-1)**2 - (squared-1))//2
        a = chi(linear + 2*double, quad + 2*double)
        b = chi(linear, quad + 2*double)
        if double:
            total[0] += (a+b)//2
            total[1] += sign*(a-b)//2
        else:
            total[0] += a
            total[1] += sign*a
    return [-x for x in total]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    target()
    check = traces_from_cycles()
    assert check == [4, 8]
    M = power_matrix()
    for r, size in [(2, 90), (4, 195)]:
        H = hasse_witt(M, r)
        value = determinant(H)
        print("Exterior power", r, "matrix size", len(H), "det mod 17", value)
        assert len(H) == size and value == 13
        trace = sum(a[i] for i, a in enumerate(H)) % P
        assert trace == check[r//2 - 1] % P
        print("Trace via cycles and via matrix", trace)
    assert 2*P-2 < 2*P <= 3*(P-1)
