"""Direct rational checks of the degree-excess estimate and the omission profiles."""
from fractions import Fraction as F
from itertools import permutations

from check_path_edge_packing import graphs
from degree_excess import coefficient


def check(graph, weights):
    mass = [F(w,sum(weights)) for w in weights]
    def expect(values):
        return sum(w*v for w,v in zip(mass,values))
    def neighbors(i):
        return [j for j in range(len(mass)) if graph[i] >> j & 1]
    d = [sum((mass[j] for j in neighbors(i)),F(0)) for i in range(len(mass))]
    p = expect(d)
    t = [sum(mass[j]*d[j] for j in neighbors(i)) for i in range(len(mass))]
    var = expect([(v-p)**2 for v in d])
    assert expect(t) == p*p+var
    f = [max(0,v-p) for v in d]
    total,second = expect(f),expect([v*v for v in f])
    for i,degree in enumerate(d):
        inside = sum(mass[j]*f[j] for j in neighbors(i))
        lhs = 2*total*inside-degree*second
        assert lhs<=0 or lhs*lhs<=degree*second*second
    checked = variance_checks = 0
    for a in (F(1,9),F(1,5),F(1,4)):
        if p<=a:
            continue
        cost = min(p/2-a*inc/degree if degree>=a else
                   (1-a)**2*(p/2-inc)/(1-degree)**2 for degree,inc in zip(d,t))
        k = coefficient(a,p,p,0)
        if k<1:
            assert cost<=(1-2*a)*p/2
            checked += 1
        if not var:
            continue
        # Choose a target strictly below every constructed profile.
        delta = max(0,(p/2-cost)/a-p)+F(1,10**8)
        k = coefficient(a,p,p,delta)
        if k<1:
            assert (1-k)*var<=p*delta
            variance_checks += 1
    return checked,variance_checks


if __name__ == '__main__':
    assert __debug__
    assert coefficient(F(1,5),F(17,80),F(17,80),0)<=F(233,240)
    cases = linear = variances = 0
    for graph in graphs(4):
        for weights in [(1,1,1,1),*permutations((1,2,3,5))]:
            l,v = check(graph,weights)
            cases += 1
            linear += l
            variances += v
    print(cases,'weighted graphs,',linear,'linear and',variances,'variance checks')
