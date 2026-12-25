"""Проверка конечных расчётов 11 и 13, без внешних зависимостей.

Скрипт проверяет матрицу порядков, её миноры и несколько численных оценок.
Он не проверяет теоремы об особенностях, когомологиях и полях.
"""
from itertools import combinations, permutations
from math import comb, lcm, prod


def det(columns, rows):
    n = len(rows)
    total = 0
    for p in permutations(range(n)):
        inv = sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        total += (-1)**inv * prod(columns[i][rows[p[i]]] for i in range(n))
    return total


def check_matrix():
    # Столбцы трёх цветов, затем четыре дополнительных дивизора.
    matrix = [(1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)]
    matrix.extend(tuple(int(i == j) for i in range(4)) for j in range(4))
    assert len(set(matrix)) == 7
    assert all(sum(c) % 2 for c in matrix)
    for r in range(1, 4):
        count = 0
        for cols in combinations(matrix, r):
            minors = [det(cols, rows) for rows in combinations(range(4), r)]
            assert any(abs(m) == 1 for m in minors), (cols, minors)
            count += 1
        assert count == comb(7, r)
        print(f"Для {count} наборов из {r} столбцов есть минор ±1.")


def check_group():
    def order(p):
        seen = set()
        ans = 1
        for i in range(len(p)):
            if i in seen:
                continue
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                length += 1
                j = p[j]
            ans = lcm(ans, length)
        return ans

    orders = [order(p) for p in permutations(range(7))
              if sum(p[i] > p[j] for i, j in combinations(range(7), 2)) % 2 == 0]
    assert len(orders) == 2520 and lcm(*orders) == 420
    print("Порядки в A7:", sorted(set(orders)), "показатель:", lcm(*orders))
    return len(orders)


def check_estimates(n):
    assert (2-1)*(3-1) == 2       # Коразмерность ранга 1.
    assert 2 + 1 + 1 > 3          # Особенность хуже каспа.
    assert 3 + 2 + 2 > 2*3        # Касп и вторая критическая точка в слое.
    assert 4 + 3 == 7             # Интерполяция двух струй порядка три.
    assert 2*n > n                # Две единицы рода над каждым из n каспов.
    print("Численные оценки для струй и одной орбиты каспов согласованы.")


if __name__ == "__main__":
    check_matrix()
    check_estimates(check_group())
