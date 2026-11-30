"""Enumerate balanced two-element label supports up to relabelling the six roots."""
from collections import Counter, defaultdict
from itertools import combinations, permutations


edges = list(combinations(range(6), 2))
edge_id = {e: j for j, e in enumerate(edges)}


def mask(positions):
    return sum(1 << j for j in positions)


pair = [frozenset(e) for e in edges]
stars = [mask(j for j, e in enumerate(pair) if i in e) for i in range(6)]
triangles = [mask(edge_id[e] for e in combinations(triple, 2))
             for triple in combinations(range(6), 3)]
independent = stars + triangles
three_colours = {a | b | c for a in independent for b in independent for c in independent}
matchings = [mask(t) for t in combinations(range(15), 3)
             if len(set().union(*(pair[j] for j in t))) == 6]
two_triangles = [
    a | b for a, b in combinations(triangles, 2)
    if all(((a | b) & star).bit_count() == 2 for star in stars)
]
extreme = matchings + two_triangles
assert len(matchings) == 15 and len(two_triangles) == 10


def supports(points):
    built = {0}
    for p in points:
        built |= {s | p for s in built}
    return built - {0}


def relabellings():
    for perm in permutations(range(6)):
        yield tuple(1 << edge_id[tuple(sorted((perm[u],perm[v])))] for u,v in edges)


def orbit(s, maps):
    positions = [j for j in range(15) if s >> j & 1]
    return {sum(p[j] for j in positions) for p in maps}


def check():
    original = supports(extreme)
    maps = list(relabellings())
    remaining = original.copy()
    counts = Counter()
    by_size = defaultdict(list)
    while remaining:
        s = min(remaining)
        group = orbit(s,maps)
        assert group <= remaining
        remaining -= group
        simple = any(s & ~t == 0 for t in three_colours)
        counts[simple, 'labelled'] += len(group)
        counts[simple, 'unlabelled'] += 1
        if not simple:
            by_size[s.bit_count()].append(s)
    print('3-colourable, labelled and unlabelled:', counts[True,'labelled'],counts[True,'unlabelled'])
    print('Remaining, labelled and unlabelled:', counts[False,'labelled'],counts[False,'unlabelled'])
    assert (counts[True,'labelled'], counts[True,'unlabelled']) == (4115,26)
    assert (counts[False,'labelled'], counts[False,'unlabelled']) == (1618,13)
    assert set(by_size[9]) == {7100} and min(by_size) == 9
    for n, chunk in sorted(by_size.items()):
        print(n, len(chunk), chunk)


if __name__ == '__main__':
    check()
