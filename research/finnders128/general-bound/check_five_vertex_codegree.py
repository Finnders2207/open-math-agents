"""Check the scalar endpoints and independently count the residual five-vertex motifs."""
from itertools import combinations
from check_codegree_stability import check_quotient
from check_pentagon_density import triangle_free_graphs


def check_identity(rows):
    n = len(rows)
    c = [[(a&b).bit_count() for b in rows] for a in rows]
    residual = first = fifth = biclique = 0
    for x in range(n):
        for y in range(n):
            first += rows[y].bit_count()*c[x][y]**2
            biclique += c[x][y]**3
            for z in range(n):
                if (rows[y] >> z) & 1:
                    fifth += c[x][y]*c[x][z]
                    if not (((rows[x] >> y) | (rows[x] >> z)) & 1):
                        residual += (c[x][y]-c[x][z])**2
    assert residual == 2*(first-fifth-biclique)
    return residual


def components(rows):
    todo = set(range(len(rows)))
    while todo:
        part = {todo.pop()}
        new = part.copy()
        while new:
            v = new.pop()
            added = {w for w in todo if rows[v] >> w & 1}
            todo -= added
            new |= added
            part |= added
        yield sorted(part)


def check_zero(rows):
    for part in components(rows):
        small = [sum(1 << j for j,v in enumerate(part) if rows[u] >> v & 1)
                 for u in part]
        check_quotient(small, [1]*len(part))


def fast_zero(rows):
    for x, row in enumerate(rows):
        outside = [i for i in range(len(rows)) if not row >> i & 1]
        counts = [(row & rows[i]).bit_count() for i in outside]
        for i,a in enumerate(outside):
            for j in range(i):
                if (rows[a] >> outside[j] & 1) and counts[i] != counts[j]:
                    return False
    return True


def check_forcing(rows):
    # The most general allowed label is the component identifier under the forced equalities.
    pairs = [(i,j) for i,j in combinations(range(len(rows)),2) if not rows[i] >> j & 1]
    parent = {pair:pair for pair in pairs}
    def root(pair):
        while parent[pair] != pair:
            parent[pair] = parent[parent[pair]]
            pair = parent[pair]
        return pair
    for x in range(len(rows)):
        outside = [i for i in range(len(rows)) if i != x and not rows[x] >> i & 1]
        for y,z in combinations(outside,2):
            if rows[y] >> z & 1:
                a = tuple(sorted((x,y)))
                b = tuple(sorted((x,z)))
                parent[root(a)] = root(b)
    for part in components(rows):
        forced = {root((i,j)) for i,j in pairs if i in part and j in part and rows[i] != rows[j]}
        assert len(forced) <= 1


if __name__ == '__main__':
    count = zero = 0
    for rows in triangle_free_graphs(6):
        count += 1
        residual = check_identity(rows)
        assert (residual == 0) == fast_zero(rows)
    total = 0
    for rows in triangle_free_graphs(7):
        total += 1
        check_forcing(rows)
        if fast_zero(rows):
            zero += 1
            check_zero(rows)
    assert total == 133501 and zero == 5041
    print(f'{count} exact moment identities; {total} forcing checks; {zero} seven-vertex zero cases classified.')
