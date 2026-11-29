"""Integer checks for dyadic rounding and the eight-fiber cost identity."""
from itertools import combinations, product
from math import gcd


def inverse_orbits(group, negate):
    seen = {group[0]}
    for v in group:
        if v not in seen:
            orbit = {v, negate(v)}
            seen.update(orbit)
            yield orbit


def connection_sets(orbits):
    for mask in range(1, 1 << len(orbits)):
        yield set().union(*(s for i, s in enumerate(orbits) if mask & (1 << i)))


def check_rational(order):
    group = range(order)
    count = 0
    for steps in connection_sets(list(inverse_orbits(group, lambda i: -i % order))):
        for f in range(1, order):
            m = order // gcd(f, order)
            labels = [(f * v % order) * m // order for v in group]
            coeff = [0] * (m // 2)
            for step in steps:
                exponent = labels[step]
                coeff[exponent % (m // 2)] += 1 if exponent < m // 2 else -1
            if any(coeff[1:]):
                continue
            eigenvalue = coeff[0]
            sign = [1 if label < m // 2 else -1 for label in labels]
            assert sum(sign) == 0
            assert all(sum(sign[(v + s) % order] for s in steps) == eigenvalue * sign[v] for v in group)
            half_edges_twice = sum(sign[v] == sign[(v + s) % order] == 1 for v in group for s in steps)
            assert 4 * half_edges_twice == order * (len(steps) + eigenvalue)
            count += 1
    return count


def check_eight():
    group = list(product(range(8), range(2)))
    orbits = list(inverse_orbits(group, lambda v: ((-v[0]) % 8, v[1])))
    cases = dense = 0
    for steps in connection_sets(orbits):
        if any(((a+c) % 8, b^d) in steps for (a,b), (c,d) in product(steps, repeat=2)):
            continue
        for k, l in product((1,3,5,7), (0,1)):
            def label(v):
                return (k*v[0] + 4*l*v[1]) % 8
            sizes = [sum(label(s) == i for s in steps) for i in range(8)]
            h = 2
            def count(indices):
                half = {v for v in group if label(v) in indices}
                assert len(half) == 8
                return sum(((a-c) % 8, b^d) in steps for (a,b), (c,d) in combinations(half, 2))
            assert count(range(4)) == h*(2*sizes[0] + 3*sizes[1] + 2*sizes[2] + sizes[3])
            if 2*sizes[3] > h:
                assert sizes[0] == sizes[2] == 0
                assert count(range(0,8,2)) == 2*h*sizes[4]
                if 25*sizes[4] > 16*h:
                    assert sizes[1] == 0
                assert 50*min(count(range(0,8,2)), count(range(4))) <= 16**2
                dense += 1
            cases += 1
    return cases, dense


if __name__ == '__main__':
    print('Rational character checks on cyclic groups:', sum(check_rational(n) for n in (2,4,8,16)))
    print('Order-eight triangle-free quotient checks and dense-slice cases:', check_eight())
