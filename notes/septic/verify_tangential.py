"""Точные проверки к запискам 36–38. Python >= 3.9, рядом нужен verify.py."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd, lcm

from verify import K, chars, inner, names, sizes


def check_character_data():
    assert sum(sizes) == 2520
    for i, chi in enumerate(chars):
        assert [inner(chi, psi) for psi in chars] == [
            int(i == j) for j in range(len(chars))
        ]
    # Размер класса 3 и класса 3^2 различен, значит эти классы фиксируются.
    assert sizes.count(sizes[2]) == sizes.count(sizes[3]) == 1
    assert chars[4][2] != chars[5][2]
    for i, chi in enumerate(chars[1:], 1):
        assert chi[6].a  # значение на 3.2^2
        if names[i] in ("6", "10", "10bar", "15"):
            assert chi[7].a == chi[8].a != 0
        elif names[i] in ("14a", "14b"):
            assert chi[3].a and chi[5].a  # 3^2 и 5
        elif names[i] == "21":
            assert chi[4].a and chi[5].a  # 4.2 и 5
        else:
            assert names[i] == "35" and chi[3].a and chi[4].a
    assert chars[2][7].a == chars[3][7].a == Fraction(-1, 2)
    assert sum(chi[0].a**2 for chi in chars[1:]) == 2519
    print("Character supports and dimensions: OK")


def cycle_lengths(g):
    unused = set(range(len(g)))
    lengths = []
    while unused:
        i = min(unused)
        length = 0
        while i in unused:
            unused.remove(i)
            i = g[i]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths, reverse=True))


def class_index(g):
    # Нерасщеплённые классы. Стабилизаторы подмножеств не содержат 7-циклов.
    types = ((1,)*7, (2,2,1,1,1), (3,1,1,1,1), (3,3,1),
             (4,2,1), (5,1,1), (3,2,2))
    return types.index(cycle_lengths(g))


def sign(g):
    return (-1)**(len(g) - len(cycle_lengths(g)))


def stabilizer(k):
    for a in permutations(range(k)):
        for b in permutations(range(7-k)):
            if sign(a) == sign(b):
                yield a + tuple(k+i for i in b), sign(a)


def check_induction(k, expected):
    pairs = list(stabilizer(k))
    assert len(pairs) == {2: 120, 3: 72}[k]
    count = Counter((class_index(g), s) for g, s in pairs)
    # Вычисление кратностей по взаимности Фробениуса.
    result = {}
    for name, chi in zip(names, chars):
        acc = K(Fraction(0))
        for (i, s), n in count.items():
            acc += K(Fraction(n*s, len(pairs))) * chi[i].bar()
        assert acc.b == 0 and acc.a.denominator == 1
        if acc.a:
            result[name] = int(acc.a)
    assert result == expected, result
    print(f"Sign induced from {k}-subset stabilizer:", result)
    if k == 3:
        for g, _ in pairs:
            order = lcm(*cycle_lengths(g))
            image = tuple(x-3 for x in g[3:])
            if order == 6:
                assert cycle_lengths(g[:3]) == (3,)
                assert lcm(*cycle_lengths(image)) == 2
            if order == 4 or cycle_lengths(g) == (3,3,1):
                assert lcm(*cycle_lengths(image)) == (4 if order == 4 else 3)


def check_local_numbers():
    for a, b, order in ((3,2,6), (4,2,4), (3,3,3)):
        assert lcm(a, b) == order
        assert (Fraction(1, a) + Fraction(1, b)).denominator == order
        # 2g=(a-1)(b-1)-gcd(a,b)+1
        assert (a-1)*(b-1) - gcd(a, b) + 1 == 2
    print("Three elliptic singularities: OK")


def check_two_blocks():
    # След инволюции обмена и ограничение на диагональную A_7.
    swap = tuple(range(7, 14)) + tuple(range(7))
    assert cycle_lengths(swap) == (2,)*7
    # В минус-пространстве получаем перестановочное представление на 7 точках.
    traces = {}
    for g in permutations(range(7)):
        if sign(g) != 1:
            continue
        fixed = sum(i == j for i, j in enumerate(g))
        if cycle_lengths(g) == (7,):
            assert fixed == 0 and chars[1][7] == chars[1][8] == K(-1)
        else:
            assert K(fixed-1) == chars[1][class_index(g)]
        traces[fixed] = traces.get(fixed, 0) + 1
    assert sum(traces.values()) == 2520
    assert sum(n*(f-1)**2 for f, n in traces.items()) == 2520
    print("14 sheets: anti-diagonal permutation module = 1 + 6")


if __name__ == "__main__":
    check_character_data()
    check_induction(2, {"6": 1, "15": 1})
    check_induction(3, {"10": 1, "10bar": 1, "15": 1})
    check_local_numbers()
    check_two_blocks()
    print("All checks passed.")

