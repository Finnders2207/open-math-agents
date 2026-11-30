"""Finite audits of walk recolouring and simultaneous triangle-coordinate ranks."""
from itertools import combinations

# Two triangles share label 0. An extra edge 3--5 belongs to neither.
TRIPLES = ((0, 1, 2), (0, 3, 4))
HOST = {tuple(sorted(pair)) for tri in TRIPLES for pair in combinations(tri, 2)} | {(3, 5)}


def allowed(x, y):
    return tuple(sorted((x, y))) in HOST


def triangle_free(rows):
    return all(not (rows[i] & rows[j]) for i, row in enumerate(rows)
               for j in range(i) if row >> j & 1)


def subgraphs(labels):
    pairs = [(i, j) for i, j in combinations(range(len(labels)), 2)
             if allowed(labels[i], labels[j])]
    rows = [0] * len(labels)

    def extend(k):
        if k == len(pairs):
            yield tuple(rows)
            return
        i, j = pairs[k]
        yield from extend(k + 1)
        if not rows[i] & rows[j]:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
            yield from extend(k + 1)
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i

    yield from extend(0)


def check_ranks(rows, labels):
    ranks = []
    for tri in TRIPLES:
        vertices = [i for i, label in enumerate(labels) if label in tri]
        ranks_here = {}
        for _ in vertices:
            for i in vertices:
                pred = tri[(tri.index(labels[i]) - 1) % 3]
                inputs = [j for j in vertices if labels[j] == pred and rows[i] >> j & 1]
                if all(j in ranks_here for j in inputs):
                    ranks_here[i] = 1 + max((ranks_here[j] for j in inputs), default=0)
        assert len(ranks_here) == len(vertices)
        ranks.append(ranks_here)

    completed = [0] * len(rows)
    for i, j in combinations(range(len(rows)), 2):
        x, y = labels[i], labels[j]
        if not allowed(x, y):
            continue
        add = True
        for tri, rank in zip(TRIPLES, ranks):
            if x in tri and y in tri:
                a, b = (i, j) if tri[(tri.index(x) + 1) % 3] == y else (j, i)
                add = rank[a] < rank[b]
        if add:
            completed[i] |= 1 << j
            completed[j] |= 1 << i
    assert all((row & upper) == row for row, upper in zip(rows, completed))
    assert triangle_free(completed)


def check_walk(rows, labels, walk):
    n = len(rows)
    t = len(walk) // 3
    assert len(walk) == 3 * t
    assert all(rows[x] >> y & 1 for x, y in zip(walk, walk[1:]))
    assert all(labels[x] == k % 3 for k, x in enumerate(walk))
    hits = [sum(row >> x & 1 for x in walk) for row in rows]
    ext = [v for v, label in enumerate(labels) if label not in (0, 1, 2)]
    assert all(hits[v] <= t + int(v not in ext) for v in range(n))
    deficit = n - 3 * min(row.bit_count() for row in rows)
    missed = []
    for k in range(t):
        colours = list(labels)
        lost = 0
        for v in ext:
            seen = [i for i, x in enumerate(walk[3*k:3*k+3]) if rows[v] >> x & 1]
            assert len(seen) <= 1
            colours[v] = (seen[0] + 1) % 3 if seen else -1
            lost += not seen
        assert all(colours[i] < 0 or colours[i] != colours[j]
                   for i, j in combinations(range(n), 2) if rows[i] >> j & 1)
        missed.append(lost)
    assert sum(missed) == sum(t - hits[v] for v in ext)
    assert min(missed) * t <= t * deficit + n


if __name__ == '__main__':
    labels = (0, 0, 1, 2, 3, 4, 5)
    count = 0
    for g in subgraphs(labels):
        check_ranks(g, labels)
        count += 1
    # Cyclic six-vertex walk and all triangle-free outside attachments; test repeated occurrences.
    labels = (0, 1, 2, 0, 1, 2, 3, 4, 5)
    rows = [0] * len(labels)
    for i in range(6):
        j = (i + 1) % 6
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    optional = [(i, j) for i, j in combinations(range(len(labels)), 2)
                if j >= 6 and allowed(labels[i], labels[j])]
    trials = 0
    for mask in range(1 << len(optional)):
        g = rows.copy()
        for k, (i, j) in enumerate(optional):
            if mask >> k & 1:
                g[i] |= 1 << j
                g[j] |= 1 << i
        if triangle_free(g):
            for t in (1, 2, 3, 10):
                check_walk(g, labels, [i % 6 for i in range(3*t)])
                trials += 1
    print(f'{count} rank completions and {trials} walk recolourings passed.')
