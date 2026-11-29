"""Check the sorted-neighborhood charge against direct fractional omissions."""
from fractions import Fraction as F
from itertools import permutations
from check_path_edge_packing import graphs
from degree_excess import coefficient


def audit(adj,weights):
    w = [F(k,sum(weights)) for k in weights]
    neighborhoods = [[j for j in range(len(w)) if mask>>j&1] for mask in adj]
    d = [sum((w[j] for j in row), F(0)) for row in neighborhoods]
    p = sum(t*k for t,k in zip(d,w))
    var = sum(k*(t-p)**2 for t,k in zip(d,w))
    checks = linear = variance = 0
    for a in (F(1,9),F(1,5),F(1,4)):
        if p<=a:
            continue
        costs = []
        for di,row in zip(d,neighborhoods):
            t = sum(w[j]*d[j] for j in row)
            if di<a:
                costs.append((p/2-t)*((1-a)/(1-di))**2)
                continue
            left = a
            removed = 0
            for j in sorted(row,key=d.__getitem__,reverse=True):
                used = min(left,w[j])
                removed += used*d[j]
                left -= used
            assert left==0
            costs.append(p/2-removed)
            mean = removed/a
            deficit = sum(w[j]*max(0,mean-d[j]) for j in row)
            assert t-mean*di<=-(di-a)*deficit/di
            checks += 1
        cost = min(costs)
        k = coefficient(a,p,p,0,max(d))
        if k<1:
            assert cost<=(1-2*a)*p/2
            linear += 1
        delta = max(0,(p/2-cost)/a-p)+F(1,10**8)
        k = coefficient(a,p,p,delta,max(d))
        if k<1 and var:
            assert (1-k)*var<=p*delta
            variance += 1
    return checks,linear,variance


if __name__=='__main__':
    assert __debug__
    results = [audit(adj,w) for adj in graphs(4) for w in [(1,1,1,1),*permutations((1,2,3,5))]]
    print(len(results),'weighted graphs;',*map(sum,zip(*results)),'sorting, linear, variance checks')
