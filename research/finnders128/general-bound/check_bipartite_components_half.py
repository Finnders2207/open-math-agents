"""Check the balanced-biclique half constructions by integer enumeration."""
from itertools import combinations, product
from check_path_edge_packing import edge_counts


def audit_two_pairs():
    # Core of size two and two balanced one-edge components; each core vertex
    # may independently miss either pair, or see either one of its ends.
    n = 6
    checked = 0
    for pattern in product((-1, 0, 1), repeat=4):
        edges = [(2, 3), (4, 5)]
        for core in range(2):
            for pair in range(2):
                side = pattern[2*core + pair]
                if side >= 0:
                    edges.append((core, 2 + 2*pair + side))
        adj = [0] * n
        for i,j in edges:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        counts = edge_counts(adj)
        half_min = min(c for mask,c in enumerate(counts) if mask.bit_count() == n // 2)
        assert 50 * half_min <= n*n
        checked += 1
    return checked


def audit_petersen():
    vertices = list(map(set, combinations(range(5), 2)))
    adj = [sum(1 << j for j,v in enumerate(vertices) if not u & v) for u in vertices]
    counts = edge_counts(adj)
    core = sum(1 << j for j,v in enumerate(vertices) if 0 in v)
    outside = (1 << 10) - 1 - core
    assert counts[core] == 0 and all((adj[j] & outside).bit_count() == 1
                                    for j in range(10) if outside >> j & 1)
    assert min(c for mask,c in enumerate(counts) if mask.bit_count() == 5) == 2


def check_cube():
    # Every balanced-bit empirical distribution of eight equally weighted samples.
    def distributions(total, length):
        if length == 1:
            yield (total,)
        else:
            for first in range(total + 1):
                for rest in distributions(total - first, length - 1):
                    yield (first,) + rest
    checked = equalities = 0
    for masses in distributions(8, 8):
        if any(sum(v for z,v in enumerate(masses) if z >> i & 1) != 4 for i in range(3)):
            continue
        coefficients = [sum(v * (-1)**((z & mask).bit_count()) for z,v in enumerate(masses))
                        for mask in range(8)]
        quadratic = sum(v * (2*v + sum(masses[z ^ (1 << i)] for i in range(3)))
                        for z,v in enumerate(masses))
        assert 8 * quadratic == sum((5 - 2*m.bit_count()) * c*c for m,c in enumerate(coefficients))
        minimum = min(sum(sorted((z^u).bit_count() for u, count in enumerate(masses)
                                 for _ in range(count))[:4]) for z in range(8))
        assert minimum <= 4
        if minimum == 4:
            assert abs(coefficients[7]) == 8 and quadratic == 32
            equalities += 1
        checked += 1
    assert equalities == 2
    return checked, equalities


if __name__ == '__main__':
    assert __debug__
    print('Two-pair attachments:', audit_two_pairs())
    audit_petersen()
    print('Petersen: 2 edges in a cheapest half')
    print('Unbiased core distributions and equality cases:', check_cube())
