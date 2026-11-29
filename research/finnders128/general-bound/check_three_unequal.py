"""Enumerate oriented halves and directly count edges on weighted 14-vertex templates."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product

rows = ((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))


def profiles(capacities,orientations=None):
    total = sum(capacities)
    seen = set()
    for signs in (product((1,-1),repeat=3) if orientations is None else orientations):
        caps = [2*capacities[2*i+int(s<0)] for i,s in enumerate(signs)]
        if sum(caps)<total:
            continue
        for order in permutations(range(3)):
            left = total
            take = [0]*3
            for i in order:
                take[i] = min(left,caps[i])
                left -= take[i]
            assert left==0
            correlations = tuple(sum(r*s*t for r,s,t in zip(row,signs,take)) for row in rows)
            assert sum(correlations)==0
            seen.add(correlations)
    return sorted(seen)


def direct_cost(scores, allocation, weights, total, x):
    # X entries are selected counts in units 1/(2 sum w). Y selection has mass 1/2.
    W = sum(weights)
    assert sum(sum(pair) for pair in allocation)==W
    incident = sum(q*(total+sign*score) for score,pair in zip(scores,allocation)
                   for sign,q in zip((1,-1),pair))
    internal = sum(q*r for q,r in allocation)
    return x*(1-x)*F(incident,8*W*total)+x*x*F(internal,4*W*W)


def repaired_cost(scores,weights,H,total,x):
    allowed = [[s for s in (1,-1) if s*v<=0] for v in scores]
    signs = min(product(*allowed),key=lambda signs: abs(sum(signs)))
    k = signs.count(1)
    assert 1<=k<=3
    capacities = [(w+H,w-H) for w in weights]
    allocation = [[q if s==o else 0 for s,q in zip((1,-1),cap)] for o,cap in zip(signs,capacities)]
    trials = []
    for i in range(4):
        candidate = [pair.copy() for pair in allocation]
        candidate[i][0] += (2-k)*2*H
        if all(0<=q<=cap for pair,caps in zip(candidate,capacities) for q,cap in zip(pair,caps)):
            trials.append(direct_cost(scores,candidate,weights,total,x))
    assert trials
    return min(trials)


if __name__=='__main__':
    assert __debug__
    A = F(1,29)
    assert (7+6*A)/17-(F(9,25)+2*A-16*A*A/3)>0
    assert F(6,17)-2+32*A/3<0
    assert (3+7*F(1,35))/160==F(1,50)
    assert (3+2*F(1,10))/160==F(1,50)
    assert 3*(1+F(2,5)-F(2,3))/(4*(1-F(1,3)))==F(33,40)<F(5,6)
    assert F(5,6)-F(5,16)>F(1,2)
    checks = repairs = favorable_checks = 0
    ratios = (F(2,5),F(1,2),F(3,5))
    # Include empty signs, coincident spectra, ties, and strongly unequal capacities.
    pairs = ((0,1),(1,1),(1,2),(1,4),(2,3),(3,5))
    for triple in combinations_with_replacement(pairs,3):
        # Orient the three heavier signs in either tetrahedral parity class.
        for reverse in (False,True):
            caps = tuple(v for i,p in enumerate(triple) for v in (p[::-1] if i==0 and reverse else p))
            total = sum(caps)
            candidates = profiles(caps)
            favorable = profiles(caps,rows)
            small = F(sum(min(p) for p in triple),total)
            for weights in ((1,1,1,1),(6,6,5,1),(5,4,2,1),(9,1,1,1),(0,1,1,1),(1,2,0,0),(1,3,5,4)):
                W = sum(weights)
                gain_num,scores = max((sum(w*abs(v) for w,v in zip(weights,s)),s) for s in candidates)
                gain = F(gain_num,total*W)
                assert gain>=F(2,5)
                checks += 1
                favored_gain,favored_scores = max((F(sum(w*abs(v) for w,v in zip(weights,s)),total*W),s) for s in favorable)
                assert favored_gain>=F(sum(sorted(weights)[:2]),W)
                for H in {0,min(weights)}:
                    h = F(H,W)
                    assert gain>=(1+2*small+2*F(min(weights),W)*(1-2*small))/(3+2*small)
                    for x in ratios:
                        b = 1-x
                        cost = repaired_cost(scores,weights,H,total,x)
                        assert cost<=x*b*(1-gain)/8+x*h*(b/12+x*(1-4*h)/6)
                        repairs += 1
                        favored_cost = repaired_cost(favored_scores,weights,H,total,x)
                        assert favored_cost<=x*b*((1-favored_gain)/8+h/12)
                        if len(set(weights))==1:
                            assert favored_cost<=x*b*(F(1,16)+h/12)
                        favorable_checks += 1
    print(checks,'orientation maxima,',repairs,'general and',favorable_checks,'parity-restricted edge-cost checks')
