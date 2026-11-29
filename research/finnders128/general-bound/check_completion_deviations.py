"""Verify the signed nonneighbor identity and its upper bound using integer counts."""
from fractions import Fraction as F
from itertools import combinations, product
from check_path_edge_packing import edge_counts, graphs


def audit(adj):
    n = len(adj)
    costs = edge_counts(adj)
    alpha = max(mask.bit_count() for mask,c in enumerate(costs) if c == 0)
    if 2*alpha >= n:
        return 0
    checked = 0
    for core,c in enumerate(costs):
        if c or core.bit_count() != alpha:
            continue
        outside = ((1 << n) - 1) ^ core
        h = [(row & core).bit_count() for row in adj]
        # Doubled signed saving before division by root weights.
        direct = baseline = gain = expected = 0
        y = F(n,2) - alpha
        for v in range(n):
            if not core >> v & 1:
                continue
            far = outside & ~adj[v]
            size = far.bit_count()
            assert size >= 2*y
            dsum = sum(alpha-2*h[j] for j in range(n) if far >> j & 1)
            direct += dsum - costs[far]
            baseline += size
            expected += size * (y/size * sum(h[j] for j in range(n) if far >> j & 1)
                                + (y/size)**2 * costs[far])
        for j in range(n):
            if outside >> j & 1:
                deg = (adj[j] & outside).bit_count()
                gain += F(alpha - 2*h[j]) * (alpha-h[j]-F(deg,2))
        assert direct == gain
        assert expected / baseline <= y*alpha/2 - y*gain/(2*baseline)
        checked += 1
    return checked


if __name__ == '__main__':
    assert __debug__
    for n in (5,6):
        print(n, sum(audit(adj) for adj in graphs(n)))
    for name, labels, edge in (
        ('Petersen', list(map(set, combinations(range(5),2))), lambda i,j: not i & j),
        ('Clebsch', range(16),lambda i,j: (i^j).bit_count() in (1,4)),
        ('Doubled pentagon', range(10),lambda i,j: (i//2-j//2)%5 in (1,4)),
    ):
        adj = [sum(1 << k for k,j in enumerate(labels) if edge(i,j)) for i in labels]
        print(name, audit(adj))
    checks = 0
    for sizes in product(range(1,4),repeat=5):
        labels = [j for j,sz in enumerate(sizes) for _ in range(sz)]
        adj = [sum(1 << k for k,j in enumerate(labels) if (i-j)%5 in (1,4)) for i in labels]
        checks += audit(adj)
    print('Unequal pentagon blow-ups', checks)
    # At (39/100,43/100) replace sqrt(2) by the rational upper bound 99/70
    # in the two decreasing occurrences of the positive improvement.
    r = F(99,70)
    assert r*r > 2
    a,u = F(39,100),F(43,100)
    lower = (3*(4-r)/16-u)/(2*r*(1-u))
    assert lower > 0 and a*(F(1,2)-a)*(F(1,2)-lower) < F(1,50)
