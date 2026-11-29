"""Exact Rayleigh certificates for the even subgroup of an order-six quotient."""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm


def verify(moduli):
    group = tuple(product(*(range(m) for m in moduli)))
    size = len(group)
    r = (size + 1) // 3
    zero = group[0]

    def add(x, y):
        return tuple((i + j) % m for i, j, m in zip(x, y, moduli))

    def neg(x):
        return tuple(-i % m for i, m in zip(x, moduli))

    points = tuple(product(range(3), group))
    # Try integer triangle waves of characters. Only their exact autocorrelations
    # enter the proof, so every candidate is a valid Rayleigh test.
    period = lcm(3, *moduli)
    tests = []
    for j, character in points:
        f = {}
        for i, g in points:
            phase = (j*i*(period//3) + sum(u*v*(period//m)
                     for u, v, m in zip(character, g, moduli))) % period
            wave = period - 4*min(phase, period-phase)
            f[i, g] = 3*period*period*wave-wave**3
        norm = sum(y*y for y in f.values())
        corr = {(i, g): F(sum(f[k, z]*f[(k+i) % 3, add(z, g)]
                               for k, z in points), norm)
                for i in (0, 1) for g in group}
        tests.append(corr)

    count = 0
    worst = F(0)
    for occupied in combinations(group, r):
        sums = {add(x, y) for x in occupied for y in occupied}
        if len(sums) != 2*r-1 or any(neg(x) in sums for x in occupied):
            continue
        if any(all(add(x, g) in sums for x in sums) for g in group if g != zero):
            continue
        differences = {add(x, neg(y)) for x in occupied for y in occupied}
        best = None
        for corr in tests:
            for t in (F(3, 4), F(7, 8), F(1), F(9, 8), F(3, 2)):
                bound = t/2 - F(7, 20)*(2-t)
                bound += sum(max(0, F(3, 2)-t+t*corr[0, g])
                             for g in group if g not in differences) / F(size)
                bound += sum(max(0, 3+2*t*corr[1, g]) for g in occupied) / F(size)
                best = bound if best is None else min(best, bound)
        assert best <= F(287, 400), (moduli, occupied, best)
        worst = max(worst, best)
        count += 1
    return count, worst


if __name__ == '__main__':
    for moduli in ((2,), (5,), (2, 2, 2), (2, 4), (8,), (11,), (14,), (17,)):
        print(moduli, *verify(moduli))
