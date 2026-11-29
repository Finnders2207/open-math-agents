"""Check the rational constants in the rooted-count and peeling bounds."""
from fractions import Fraction as F
from itertools import combinations, permutations


def local_threshold(target, scale):
    maximum = F(1, 16) + 3*scale/16 + scale**2/64
    assert 2*target <= maximum <= 4*target
    coefficient = maximum * (1 - maximum/(4*target))
    assert 0 < coefficient <= target
    return scale**2 * coefficient


def peel(cap, bins, claimed):
    total = F(0)
    width = F(1, 32*bins)
    for i in range(1, bins+1):
        removed = i*width
        target = F(1,50) - (cap-F(4,50))*removed/(1-removed)**2
        if target <= F(1,64):
            continue
        scale = 14*(target-F(1,64))
        total += width*(1-removed)**4 * local_threshold(target,scale)
    assert total > claimed
    print(bins, 'strips, count times 10^12 exceeds', (10**12 * total).__floor__())


def check_count_formula(graph):
    n = len(graph)
    for v in range(n):
        outside = [x for x in range(n) if x not in graph[v]]
        counts = {x:len(graph[x] & graph[v]) for x in outside}
        product = sum(counts[x]*counts[y] for x,y in combinations(outside,2) if y in graph[x])
        walks = sum(a in graph[v] and b in graph[a] and c in graph[b] and d in graph[c] and v in graph[d]
                    for a,b,c,d in permutations([x for x in range(n) if x != v],4))
        assert 2*product == walks


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable Python assertions')
    threshold = local_threshold(F(1,50), F(1,16))
    assert threshold == F(2851431,137438953472) > F(1,48200)
    print('Rooted threshold', threshold)
    peel(F(1,4), 128, F(1,8_000_000))
    peel(F(1,5), 64, F(1,6_000_000))
    removed = F(1,23)
    assert ((1-removed)**2/70 + removed/5)/(1+removed)**2 == F(403,20160) < F(1,50)
    pentagon = [{(i-1)%5,(i+1)%5} for i in range(5)]
    pairs = list(map(set,combinations(range(5),2)))
    petersen = [{j for j,q in enumerate(pairs) if p.isdisjoint(q)} for p in pairs]
    check_count_formula(pentagon)
    check_count_formula(petersen)
    print('Cycle multiplicities agree on C5 and Petersen')
