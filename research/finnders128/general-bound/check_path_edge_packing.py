"""Audit the sparse-half inequality on six vertices and the transversal construction on five."""
from fractions import Fraction
from itertools import combinations


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [0] * n
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                if adj[x] & adj[y]:
                    break
                adj[x] |= 1 << y
                adj[y] |= 1 << x
        else:
            yield adj


def edge_counts(adj):
    counts = [0] * (1 << len(adj))
    for mask in range(1, len(counts)):
        lower = mask & (mask - 1)
        index = (mask ^ lower).bit_length() - 1
        counts[mask] = counts[lower] + (adj[index] & lower).bit_count()
    return counts


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


def check_halves():
    n = 6
    all_vertices = (1 << n) - 1
    checked = 0
    for adj in graphs(n):
        counts = edge_counts(adj)
        optimum = min(counts[s] for s in range(1 << n) if s.bit_count() == n // 2)
        degree = max(mask.bit_count() for mask in adj)
        for first in range(1 << n):
            h = n // 2 - first.bit_count()
            if counts[first] or h <= 0:
                continue
            for second in subsets(all_vertices ^ first):
                j = n // 2 - second.bit_count()
                if j <= 0:
                    assert optimum * (2 * second.bit_count())**2 <= counts[second] * n**2
                else:
                    rest = all_vertices ^ first ^ second
                    p = counts[first | rest] - counts[rest]
                    bound = (degree * h + p) * h * j + counts[second] * h**2
                    assert optimum * (h + j)**2 <= bound
                checked += 1
    return checked


def check_transversals():
    n = 5
    checked = 0
    for adj in graphs(n):
        edges = [(x, y) for x, y in combinations(range(n), 2) if adj[x] >> y & 1]
        counts = edge_counts(adj)
        for first in range(1 << n):
            if counts[first]:
                continue
            inside = {x for x in range(n) if first >> x & 1}
            paths = []
            for x, y in edges:
                if x in inside or y in inside:
                    continue
                for a in inside:
                    for b in inside:
                        if (adj[x] >> a & 1) and (adj[y] >> b & 1):
                            assert a != b
                            path = [tuple(sorted((a, x))), (x, y), tuple(sorted((y, b)))]
                            paths.append(sum(1 << edges.index(e) for e in path))
            for removed in range(1 << len(edges)):
                if any(removed & path == 0 for path in paths):
                    continue
                deleted = [e for i, e in enumerate(edges) if removed >> i & 1]
                second = {y for x in inside for y in range(n) if adj[x] >> y & 1
                          and tuple(sorted((x, y))) not in deleted}
                assert all((x, y) in deleted for x, y in edges if x in second and y in second)
                assert all(tuple(sorted((x, y))) in deleted for x in inside
                           for y in range(n) if y not in second and adj[x] >> y & 1)
                checked += 1
    return checked


if __name__ == '__main__':
    t = Fraction(1, 50)
    k = Fraction(1, 16)
    assert 4*t - k == Fraction(7, 400)
    assert t - (k - 2*t)**2 / (4*t) == Fraction(7, 512)
    z = Fraction(1, 177)
    assert (k + 2*z - 2*t)**2 < 4*t*(t-z)
    print('six-vertex half bounds', check_halves())
    print('five-vertex path transversals', check_transversals())
