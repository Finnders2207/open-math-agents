"""Exact checks of color-class halves and the exchange in an equitable example."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def cheapest_color_half(sizes, edges):
    k = len(sizes)
    total = sum(sizes)
    best = sum(edges.values())
    for mask in range(1 << k):
        full = [i for i in range(k) if mask >> i & 1]
        missing = total-2*sum(sizes[i] for i in full)
        if missing < 0:
            continue
        base = sum(edges[i,j] for i,j in combinations(full,2))
        for i in range(k):
            if i in full or not sizes[i] or missing > 2*sizes[i]:
                continue
            cross = sum(edges[tuple(sorted((i,j)))] for j in full)
            best = min(best,base+Q(missing,2*sizes[i])*cross)
    return best


def check_colors():
    rng = Random(128)
    counts = []
    for k,ratio in [(5,Q(1,5)),(6,Q(7,34))]:
        tested = 0
        for _ in range(400):
            sizes = [rng.randrange(1,16) for _ in range(k)]
            edges = {(i,j):rng.randrange(1+sizes[i]*sizes[j]) for i,j in combinations(range(k),2)}
            assert cheapest_color_half(sizes,edges) <= ratio*sum(edges.values())
            tested += 1
        counts.append(tested)
    assert cheapest_color_half([2]*5,{p:4 for p in combinations(range(5),2)}) == 8
    assert Q(309,1190)-Q(110,119)**2/(4*Q(14,17)) == Q(8,29155)
    print('Unequal color tests:', counts, 'and sharp balanced five-partite example.')


def check_exchange():
    vertices = [(color,x) for color in range(5) for x in range(8)]
    edges = [(v,w) for v,w in combinations(vertices,2)
             if v[0]!=w[0] and (v[1]-w[1])%8 in (1,7)]
    def weight(v, moved):
        if v == (0,0):
            return 1-moved
        if v[0] in (0,1):
            return 1
        if v[1] in (1,7):
            return Q(4+moved,6)
        return 0
    costs = []
    for moved in [0,1]:
        assert sum(weight(v,moved) for v in vertices) == len(vertices)/2
        costs.append(sum(weight(v,moved)*weight(w,moved) for v,w in edges))
    assert len(edges)==160 and costs == [32,29]
    print('40-vertex equitable triangle-free graph, exchange costs:', *costs)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check_colors()
    check_exchange()
