"""Check the Clebsch parity-cut identity directly on rational half profiles."""
from fractions import Fraction as F
from itertools import combinations
from random import Random

LABELS = [v for v in range(32) if v.bit_count() % 2 == 0]
SIGNS = [[1 - 2 * ((v >> i) & 1) for v in LABELS] for i in range(5)]
EDGES = [(u, v) for u, v in combinations(range(16), 2)
         if (LABELS[u] ^ LABELS[v]).bit_count() == 4]


def check(masses, edges):
    total = sum(masses)
    weights = [F(k, total) for k in masses]
    degrees = [F(0)] * 16
    for u, v in edges:
        degrees[u] += weights[v]
        degrees[v] += weights[u]
    density = sum(w * d for w, d in zip(weights, degrees))
    bias = [sum(w * s for w, s in zip(weights, signs)) for signs in SIGNS]
    linear = sum(map(abs, bias))
    squared = sum(m * m for m in bias)
    scale = 5 + 2 * linear + squared
    total_cost = F(0)
    slack = F(0)
    exact_slack = F(0)
    for mean, signs in zip(bias, SIGNS):
        factor = 1 + abs(mean)
        eps = sum(w * d * (s - mean) for w, d, s in zip(weights, degrees, signs))
        slack += abs(eps)
        exact_slack += mean * eps + factor * abs(eps)
        costs = []
        for side in (1, -1):
            half = [w * (1 + side * (s - mean) / factor) / 2 for w, s in zip(weights, signs)]
            assert sum(half) == F(1, 2) and all(0 <= x <= w for x, w in zip(half, weights))
            costs.append(sum(half[u] * half[v] for u, v in edges))
        total_cost += factor**2 * min(costs)
    assert 4 * total_cost == density * (1 + linear) - exact_slack
    assert 4 * total_cost <= density * (1 + linear) - slack
    if edges == EDGES:
        concentration = sum(w*w for w in weights)
        assert density == F(1, 4) + concentration - squared / 4
        if concentration <= F(2, 25):
            assert total_cost / scale < F(1, 50)
        if max(degrees) <= F(125, 372):
            assert total_cost / scale <= F(1, 50)


def main():
    rng = Random(128)
    cases = [[int(i < k) for i in range(16)] for k in range(1, 17)]
    cases += [[rng.randrange(4, 11) for _ in LABELS] for _ in range(32)]
    cases += [[rng.randrange(10) for _ in LABELS] for _ in range(48)]
    for masses in cases:
        check(masses, EDGES)
        check(masses, [edge for edge in EDGES if rng.randrange(3)])
    assert F(193, 4)**2 < 4 * 33 * F(357, 20)
    b = F(125, 372)
    assert 5 * (16*b-4) / (1024*b) == F(1, 50)
    print(f"PASS: exact cut identities for {len(cases)} weightings, each with full and thinned edges.")


if __name__ == "__main__":
    main()
