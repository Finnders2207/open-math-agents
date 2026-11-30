"""Check both mass balancing and the crossing cost by explicit rational profiles."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def run(rng):
    count = 4
    weights = [rng.randint(0,12) for _ in range(4*count)]
    n = sum(weights)
    if not n:
        return
    w = [F(a,n) for a in weights]
    colours = [list(range(i*count,(i+1)*count)) for i in range(4)]
    parts = [sorted(colours[:2],key=lambda c:-sum(w[i] for i in c)),
             sorted(colours[2:],key=lambda c:-sum(w[i] for i in c))]
    parts.sort(key=lambda part:sum(w[i] for i in part[0])-sum(w[i] for i in part[1]))
    (large,small),(fixed,other) = parts
    y = sum(w[i] for i in fixed+other)
    c = sum(w[i] for i in fixed)
    if not c:
        return
    edges = [(i,j) for i,j in combinations(range(4*count),2) if i//count!=j//count and rng.randrange(2)]
    gaps = [F(1,2)-sum(w[i] for i in col) for col in (large,small)]
    costs = []
    for col,g in zip((large,small),gaps):
        assert 0<=g<=c
        z = [w[i] if i in col else w[i]*g/c if i in fixed else F(0) for i in range(4*count)]
        assert sum(z)==F(1,2)
        costs.append(sum(z[i]*z[j] for i,j in edges))
    crossing = sum(w[i]*w[j] for i,j in edges if
                   (i in large+small and j in fixed) or (j in large+small and i in fixed))
    u = (sum(w[i] for i in large)-sum(w[i] for i in small))/2
    assert (costs[0]*gaps[1]+costs[1]*gaps[0])/y == (y/4-u*u/y)*crossing/c

    x = 1-y
    if c >= F(1,2) or not x:
        return
    need = F(1,2)-c
    average = F(0)
    for col in (large,small):
        mass = sum(w[i] for i in col)
        assert 0 < need <= mass
        z = [w[i] if i in fixed else w[i]*need/mass if i in col else F(0) for i in range(4*count)]
        assert sum(z) == F(1,2)
        average += mass/x * sum(z[i]*z[j] for i,j in edges)
    assert average == need/x * crossing

    degrees = [sum(w[j] for j in range(4*count) if (min(i,j),max(i,j)) in edges)
               for i in range(4*count)]
    rho = sum(a*b for a,b in zip(w,degrees))
    for col in (large,small):
        core = col+other
        h = F(1,2)-sum(w[i] for i in core)
        assert h >= 0
        j0 = sum(w[i]*w[j] for i,j in edges if i in core and j in core)
        volume = sum(w[i]*degrees[i] for i in core)
        z = [w[i] if i in core else w[i]*2*h/(1+2*h) for i in range(4*count)]
        cost = sum(z[i]*z[j] for i,j in edges)
        assert sum(z) == F(1,2)
        assert cost * (1+2*h)**2 == j0+2*h*volume+2*h*h*rho


if __name__ == '__main__':
    assert __debug__
    rng=Random(128)
    for _ in range(500):
        run(rng)
    assert F(8,25)/16==F(1,50)
    assert F(2,3)/36==F(2,3)*F(1,3)/12==F(1,54)
    print('PASS: cut trials and core-completion identities on 500 weighted four-colour graphs.')
