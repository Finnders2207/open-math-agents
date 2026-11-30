"""Replay the sorted-weight certificate for every distance-two Clebsch translation."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import gcd
from pathlib import Path
import gzip

# Even five-bit strings; consecutive entries differ by the translation 3.
LABELS = tuple(base ^ layer ^ flip for layer in (0, 30)
               for base in (0, 24, 20, 12) for flip in (0, 3))
assert len(set(LABELS)) == 16 and all(x.bit_count() % 2 == 0 for x in LABELS)
ADJ = [tuple(j for j, w in enumerate(LABELS) if (v ^ w).bit_count() == 4) for v in LABELS]
ROWS = [sum(1 << j for j in row) for row in ADJ]
for u in range(16):
    for v in range(16):
        if u // 8 == v // 8:
            edge = u % 8 // 2 != v % 8 // 2 and u % 2 != v % 2
        else:
            edge = u % 8 // 2 == v % 8 // 2
        assert (v in ADJ[u]) == edge

PAIRS = tuple(combinations_with_replacement(range(8), 2))
TRIPLES = tuple(combinations_with_replacement(range(8), 3))
stats = Counter()


def independent(mask):
    return all(not mask & ROWS[u] for u in range(16) if mask >> u & 1)


def menus():
    cores = []
    for mask in range(1, 1 << 16):
        if independent(mask) and all(mask >> u & 1 or mask & ROWS[u] for u in range(16)):
            cores.append(mask)
    for choices in range(16):
        cores.append(sum(3 << (2*i + (0 if choices >> i & 1 else 8)) for i in range(4)))
    for mask in range(1 << 16):
        if mask.bit_count() == 8 and sum((mask & ROWS[u]).bit_count()
                                         for u in range(16) if mask >> u & 1) == 8:
            cores.append(mask)
    return [(core, mode) for core in cores for mode in range(4)]


MENUS = menus()


def canonical(order):
    # Exchange layers to put the first position in layer zero; rename columns by first appearance.
    translation = 4 if order[0] >= 4 else 0
    cols = {}
    out = []
    for pos in order:
        pos ^= translation
        col = cols.setdefault(pos % 4, len(cols))
        out.append(str(pos // 4 * 4 + col))
    return ''.join(out)


def prefix(order):
    support = [0]*8
    out = []
    for i in map(int, order):
        support[i] = 1
        out.append(tuple(support))
    return tuple(out)


def mid(p, q):
    a, b = sum(p), sum(q)
    raw = [x*b+y*a for x,y in zip(p,q)]
    g = gcd(*raw)
    return tuple(v//g for v in raw)


def checked_profile(p, z):
    assert len(z) == 16 and sum(z) == sum(p) and all(0 <= a <= p[i//2] for i,a in enumerate(z))
    return tuple(z), tuple(sum(z[j] for j in row) for row in ADJ)


@lru_cache(maxsize=32768)
def greedy(p, menu):
    assert 0 <= menu < len(MENUS)
    core, mode = MENUS[menu]
    z = [0]*16
    remaining = sum(p)
    while remaining:
        available = [i for i in range(16) if z[i] < p[i//2]]
        def priority(i):
            return (0 if core >> i & 1 else 1, sum(z[j] for j in ADJ[i]),
                    -p[i//2] if mode & 1 else 0, -i if mode & 2 else i)
        i = min(available, key=priority)
        take = min(remaining,p[i//2]-z[i])
        z[i] += take
        remaining -= take
    return checked_profile(p,z)


def check_equality_face(tied):
    """Any equality point is supported on vertices with zero diagonal excess."""
    if not tied:
        return
    extremal = (2,2,2,0,1,1,1,0)
    if all(p == extremal for p in tied):
        return
    if all(p == (1,1,1,0,1,1,1,0) for p in tied):
        # Two pairs in X cost two matching edges, and the unused column in Y costs zero.
        candidate = (0,1,2,3,12,13)
        assert sum(v in ADJ[u] for u in candidate for v in candidate) == 4
        assert 54*2 < 12**2
        return
    support = {i for p in tied for i,v in enumerate(p) if v}
    # Within these three pairs the entire induced graph is bipartite.
    assert support <= {0,1,4}
    half_a = {0,1}
    for u in range(16):
        for v in ADJ[u]:
            if u//2 in support and v//2 in support:
                assert (u in half_a) != (v in half_a)


def verify_mix(vertices, trials, cubic=False):
    # The cell denominators in each pair agree across trials. Test their numerators.
    def cross(a,b):
        return sum(x*y for x,y in zip(a[0],b[1]))
    sizes = [sum(p) for p in vertices]
    weight = sum(n for n,_ in trials)
    assert weight > 0 and all(n > 0 for n,_ in trials)
    excess = {}
    for i,j in PAIRS:
        total = sum(n*cross(z[i],z[j]) for n,z in trials)
        excess[i,j] = 27*total - 4*weight*sizes[i]*sizes[j]
    check_equality_face([vertices[i] for i in range(8) if excess[i,i] == 0])
    if cubic:
        for i,j,k in TRIPLES:
            assert excess[i,j]*sizes[k]+excess[i,k]*sizes[j]+excess[j,k]*sizes[i] <= 0
    else:
        assert max(excess.values()) <= 0


def tree(vertices, tokens):
    tag = next(tokens)
    op, code = tag[0], tag[1:]
    stats[op] += 1
    if op in ('S','R'):
        a,b = map(int,code)
        assert 0 <= a < b < 8
        if op == 'S':
            point = mid(vertices[a], vertices[b])
        else:
            # The normalized sum lies on the same edge in proportion to the denominators.
            point = tuple(x+y for x,y in zip(vertices[a],vertices[b]))
        for index in (a,b):
            child = list(vertices)
            child[index] = point
            tree(child,tokens)
    elif op == 'I':
        mask = int(code)
        assert 0 < mask < 65536 and independent(mask)
        for p in vertices:
            assert 1000*sum(p[i//2] for i in range(16) if mask >> i & 1) >= 820*sum(p)
    elif op == 'B':
        check_equality_face([p for p in vertices if 54*sum(p[k]*p[k+4] for k in range(4)) == 4*sum(p)**2])
        for i,j in PAIRS:
            p,q = vertices[i],vertices[j]
            mixed = sum(p[k]*q[k+4]+q[k]*p[k+4] for k in range(4))
            assert 27*mixed <= 4*sum(p)*sum(q)
    else:
        assert op in ('H','T','M')
        if op == 'M':
            terms = [(int(next(tokens)),int(next(tokens))) for _ in range(int(code))]
        else:
            terms = [(int(code),1)]
        verify_mix(vertices, [(n,[greedy(p,m) for p in vertices]) for m,n in terms], op=='T')


def verify_equality_cases():
    uniform = min(sum((ROWS[i] & mask).bit_count() for i in range(16) if mask >> i & 1)
                  for mask in range(65536) if mask.bit_count() == 8)
    assert uniform == 8  # Four unordered edges out of 16².
    p = (2, 2, 2, 0, 1, 1, 1, 0)
    weights = tuple(p[i//2] for i in range(16))
    active = [i for i,w in enumerate(weights) if w]
    best = sum(p)**2
    for mask in range(1 << len(active)):
        full = [i for j,i in enumerate(active) if mask >> j & 1]
        deficit = sum(p)-sum(weights[i] for i in full)
        if deficit < 0:
            continue
        cost = sum(weights[i]*weights[j] for i in full for j in full if i < j and j in ADJ[i])
        if deficit == 0:
            best = min(best,cost)
        else:
            for pivot in active:
                if pivot not in full and deficit <= weights[pivot]:
                    best = min(best,cost+deficit*sum(weights[i] for i in full if i in ADJ[pivot]))
    assert best == 6 and 54*best == (2*sum(p))**2
    assert 41*(50-41)*54 < 2*100**2


def main():
    verify_equality_cases()
    order_counts = Counter(canonical(p) for p in permutations(range(8)))
    assert len(order_counts) == 840 and set(order_counts.values()) == {48}
    path = Path(__file__).with_name('clebsch_translation_proof.txt.gz')
    with gzip.open(path,'rt') as proof:
        for line in proof:
            order, mode, *body = line.split()
            assert order_counts.pop(order) == 48
            vertices = prefix(order)
            stats[mode] += 1
            if mode == 'tree':
                tokens = iter(body)
                tree(vertices,tokens)
                assert next(tokens,None) is None
            else:
                assert mode in ('ok','mix')
                tokens = iter((['1'] if mode=='ok' else []) + body)
                trials = []
                for weight in tokens:
                    profiles = []
                    for p in vertices:
                        mask = int(next(tokens),16)
                        assert 0 <= mask < 65536
                        profiles.append(checked_profile(p,[mask >> i & 1 for i in range(16)]))
                    trials.append((int(weight), profiles))
                verify_mix(vertices,trials)
    assert not order_counts
    print('PASS: all 40,320 pair orders in 840 orbits.', dict(sorted(stats.items())))


if __name__ == '__main__':
    assert __debug__
    main()
