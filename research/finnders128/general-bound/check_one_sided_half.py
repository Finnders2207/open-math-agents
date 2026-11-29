"""Exact construction audit for unequal complementary neighborhood classes."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def verify(core, pairs, paired_anchor=False):
    """Compute the mean costs against actual core signatures in original mass units."""
    n = sum(core) + sum(M + l for M, l, _ in pairs)
    a = F(sum(core), n)
    if a > F(2, 5):
        return 'large core'
    anchors = [row for row in pairs if not paired_anchor or row[1]]
    if not anchors:
        return 'independent'
    M, l, signature = max(anchors, key=lambda row: row[0])
    others = pairs.copy()
    others.remove((M, l, signature))
    L = sum(row[0] for row in pairs)
    k = F(n, 2) - L
    if k <= 0:
        return 'independent'
    d = sum(large - small for large, small, _ in pairs)
    target = a * (1 - a) * n*n / 12
    assert all(large >= small >= 0 and 2 * sum(core[j] for j in s) == sum(core)
               for large, small, s in pairs)
    if 2*(M-l) >= d:
        fill = F(n, 2) - M - sum(small for _,small,_ in others)
        hit = sum(F(core[j], sum(core)//2)
                  * sum(F(small, 2) for _,small,_ in others)
                  for j in range(len(core)) if j not in signature)
        assert 0 <= fill <= sum(core)/2
        cost = min(k*M, fill*hit)
        branch = 'dominant'
    else:
        scores = [sum(large for large,_,s in others if j in s) for j in range(len(core))]
        g = sum(F(2*core[j], sum(core))*scores[j] for j in range(len(core)) if j not in signature)
        h = sum(F(2*core[j], sum(core))*scores[j] for j in signature)
        assert g+h == L-M
        assert k+M-l <= F(sum(core),2)
        cost = min(k*M, k*g, (k+M-l)*h)
        branch = 'distributed'
    assert cost <= target
    if a == F(2,5) and d:
        assert cost < target
    return branch


def run():
    counts = {}
    def record(core,pairs):
        verify(core,pairs,paired_anchor=True)
        kind = verify(core,pairs)
        counts[kind] = counts.get(kind,0) + 1
    # Four equal core classes have exactly three complementary signatures.
    signs = [frozenset((0,i)) for i in (1,2,3)]
    all_core = frozenset(range(4))
    for masses in product(range(4), repeat=6):
        pairs = []
        for i,(u,v) in enumerate(zip(masses[::2],masses[1::2])):
            if u+v:
                pairs.append((max(u,v), min(u,v), signs[i] if u>=v else all_core-signs[i]))
        if pairs:
            record([1]*4, pairs)
    rng = Random(128)
    for _ in range(4000):
        m = rng.choice([6,8,10])
        core = [rng.randint(1,5) for _ in range(m//2)]
        core = core + core[::-1]
        signs = [frozenset(s) for k in range(1,m) for s in combinations(range(m),k)
                 if 0 in s and 2*sum(core[j] for j in s) == sum(core)]
        pairs = []
        for s in rng.sample(signs,min(len(signs),rng.randint(1,14))):
            v,u = rng.randint(1,14), rng.randint(0,14)
            pairs.append((max(v,u), min(v,u), s if v>=u else frozenset(range(m))-s))
        record(core,pairs)
    assert all(counts[b] for b in ['independent','dominant','distributed','large core'])
    print(counts)


if __name__ == '__main__':
    assert __debug__
    run()
