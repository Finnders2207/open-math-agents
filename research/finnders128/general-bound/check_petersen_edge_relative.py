"""Check the odd-graph profile probabilities and the sharp Petersen endpoint."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def verify(k, weights, p):
    m = 2*k+1
    labels = [sum(1 << i for i in a) for a in combinations(range(m), k)]
    assert len(labels) == len(weights)
    total = sum(weights)
    stars = [[v for v, a in enumerate(labels) if a >> i & 1] for i in range(m)]
    masses = [sum(weights[v] for v in star) for star in stars]
    if max(masses) >= p*total:
        return False
    choices = []
    for i in range(m):
        for j in range(m):
            if i == j:
                continue
            union = set(stars[i]) | set(stars[j])
            outside = [v for v in range(len(labels)) if v not in union]
            assert all(labels[a] & labels[b] for a, b in combinations(outside, 2))
            if sum(weights[v] for v in outside) >= p*total:
                return False
            extra = set(stars[j]) - set(stars[i])
            q = (p*total - masses[i]) / sum(weights[v] for v in extra)
            profile = [F(1) if v in stars[i] else q if v in extra else F(0)
                       for v in range(len(labels))]
            assert 0 < q <= 1 and sum(x*y for x, y in zip(weights, profile)) == p*total
            choices.append((1/q, profile))
    den = sum(w for w, _ in choices)
    for u, v in combinations(range(len(labels)), 2):
        if labels[u] & labels[v]:
            continue
        numerator = sum(w*profile[u]*profile[v] for w, profile in choices)
        assert numerator == 2*k*k
        assert numerator/den <= F(2*k, k+1)*(p-F(k,m))
    return True


if __name__ == '__main__':
    rng = Random(1285)
    active = cases = 0
    for k, trials in [(1, 25), (2, 120), (3, 16), (4, 2)]:
        m = 2*k+1
        labels = list(combinations(range(m), k))
        for t in range(trials):
            weights = [10 if t == 0 else rng.randint(8, 12) for _ in labels]
            for p in (F(1, 2), (F(1, 2)+F(k, m))/2):
                active += verify(k, weights, p)
                cases += 1
    pairs = list(map(set, combinations(range(5), 2)))
    def edges(vertices):
        return sum(pairs[u].isdisjoint(pairs[v]) for u, v in combinations(vertices, 2))
    assert [min(edges(s) for s in combinations(range(10), k)) for k in (4,5)] == [0,2]
    print(f'PASS: {cases} weighted odd-graph trials, {active} complete distributions; Petersen minima 0 and 2.')
