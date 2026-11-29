"""Exhaustive ten-vertex endpoint audit. Pipe in nauty-geng -tq 10."""
from collections import Counter
from itertools import combinations
import sys


def decode_graph6(line):
    assert len(line) == 9 and ord(line[0]) - 63 == 10
    bits = [((ord(ch) - 63) >> shift) & 1
            for ch in line[1:] for shift in range(5, -1, -1)]
    rows = [0] * 10
    for (v, u), bit in zip(((v, u) for v in range(10) for u in range(v)), bits):
        if bit:
            rows[v] |= 1 << u
            rows[u] |= 1 << v
    return rows


def template(vertices, adjacent):
    return [sum(1 << j for j, v in enumerate(vertices) if adjacent(u, v))
            for u in vertices]


def isomorphic(rows, other):
    def extend(mapping, used):
        i = len(mapping)
        if i == len(rows):
            return True
        for j in range(len(other)):
            if used >> j & 1 or rows[i].bit_count() != other[j].bit_count():
                continue
            if all((rows[i] >> k & 1) == (other[j] >> v & 1)
                   for k, v in enumerate(mapping)):
                if extend(mapping + [j], used | (1 << j)):
                    return True
        return False
    return extend([], 0)


def audit(lines):
    templates = {
        'pentagon': template(range(10), lambda u, v: (u // 2 - v // 2) % 5 in (1, 4)),
        'Petersen': template(list(map(set, combinations(range(5), 2))), set.isdisjoint),
    }
    sizes = [m.bit_count() for m in range(1024)]
    halves = [m for m, k in enumerate(sizes) if k == 5]
    counts = Counter()
    for line in lines:
        rows = decode_graph6(line.strip())
        assert all(not (rows[u] & rows[v]) for u, v in combinations(range(10), 2)
                   if rows[u] >> v & 1)
        edges = [0] * 1024
        alpha = 0
        for mask in range(1, 1024):
            bit = mask & -mask
            rest = mask ^ bit
            edges[mask] = edges[rest] + (rows[bit.bit_length()-1] & rest).bit_count()
            if edges[mask] == 0:
                alpha = max(alpha, sizes[mask])
        counts['graphs'] += 1
        if alpha != 4:
            continue
        counts['alpha=4'] += 1
        minimum = min(edges[mask] for mask in halves)
        assert minimum <= 2
        if minimum == 2:
            names = [name for name, model in templates.items() if isomorphic(rows, model)]
            assert len(names) == 1
            counts[names[0]] += 1
    assert counts['pentagon'] == counts['Petersen'] == 1
    print(dict(counts))
    return counts


if __name__ == '__main__':
    assert __debug__
    audit(sys.stdin)
