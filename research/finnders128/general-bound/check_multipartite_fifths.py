"""Exhaust triples of five-vertex parts up to relabelling of the first pair and last part."""
from collections import Counter
from itertools import combinations_with_replacement, permutations


def first_pairs():
    masks = [s for s in range(32) if s.bit_count() in (2, 3)]
    maps = [[sum((s >> j & 1) << perm[j] for j in range(5)) for s in range(32)]
            for perm in permutations(range(5))]
    seen = set()
    for rows in combinations_with_replacement(masks, 5):
        if rows in seen:
            continue
        if any(sum(s >> j & 1 for s in rows) not in (2, 3) for j in range(5)):
            continue
        seen.update(tuple(sorted(mapping[s] for s in rows)) for mapping in maps)
        yield rows


def second_part_options(rows):
    options = []
    for a in range(32):
        if a.bit_count() not in (2, 3):
            continue
        available = 31
        for i in range(5):
            if a >> i & 1:
                available &= ~rows[i]
        b = available
        while b:
            if b.bit_count() in (2, 3):
                options.append(a | b << 5)
            b = (b - 1) & available
    return options


def classify(rows, last):
    adj = [set() for _ in range(15)]
    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)
    for a, row in enumerate(rows):
        for b in range(5):
            if row >> b & 1:
                add(a, b + 5)
    for c, mask in enumerate(last, 10):
        for v in range(10):
            if mask >> v & 1:
                add(c, v)
    colors = {}
    bipartite = True
    for root in range(15):
        if root in colors:
            continue
        colors[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in colors:
                    colors[v] = colors[u] ^ 1
                    stack.append(v)
                elif colors[v] == colors[u]:
                    bipartite = False
    if bipartite:
        return 'bipartite'
    # Recover the template independently by walking around the first pair.
    walk = [0]
    while True:
        neighbors = {u for u in adj[walk[-1]] if u < 10}
        assert len(neighbors) == 2
        if len(walk) > 1:
            neighbors.remove(walk[-2])
        nxt = min(neighbors)
        if nxt in walk:
            assert nxt == 0 and len(walk) == 10
            break
        walk.append(nxt)
    labels = {v: i % 5 for i, v in enumerate(walk)}
    for c in range(10, 15):
        candidates = [i for i in range(5) if all((labels[v] - i) % 5 in (1, 4) for v in adj[c])]
        assert len(candidates) == 1
        labels[c] = candidates[0]
    assert all(len({labels[v] for v in range(start, start + 5)}) == 5 for start in (0, 5, 10))
    for u in range(15):
        for v in range(u):
            assert (v in adj[u]) == (u//5 != v//5 and (labels[u]-labels[v]) % 5 in (1, 4))
    return 'five-cycle template'


def audit():
    counts = Counter()
    for rows in first_pairs():
        counts['first pairs'] += 1
        options = second_part_options(rows)
        if any(sum(mask >> v & 1 for mask in options) == 0 for v in range(10)):
            continue
        for last in combinations_with_replacement(options, 5):
            # Bit-sliced addition gives the five relative degrees in both older parts.
            ones = twos = fours = 0
            for mask in last:
                carry = ones & mask
                ones ^= mask
                fours |= twos & carry
                twos ^= carry
            if twos == 1023 and not fours:
                counts[classify(rows, last)] += 1
    assert counts['bipartite'] and counts['five-cycle template']
    return counts


if __name__ == '__main__':
    print(dict(audit()))
