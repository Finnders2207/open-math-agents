"""Check the rational endpoint and the cut identities directly on graphs up to order six."""
from fractions import Fraction as F
from itertools import combinations

r = F(183,1000)
q = r/(1-r)
margin = 1 + F(7,11)*(q+q**3/6+3*q**5/40) - F(25,4)*r
assert margin > 0
assert F(7,11)*(1+F(1,32)+F(3,2048))/(1-r)**2 < 2
count = 0
for n in range(1,7):
    pairs = list(combinations(range(n),2))
    for mask in range(1 << len(pairs)):
        edges = [edge for i,edge in enumerate(pairs) if mask >> i & 1]
        neighbors = [set() for _ in range(n)]
        for v,w in edges:
            neighbors[v].add(w)
            neighbors[w].add(v)
        if any(neighbors[v] & neighbors[w] for v,w in edges):
            continue
        # Clearing denominators, the centered-neighborhood inner product on every edge.
        for v,w in edges:
            a,b = len(neighbors[v]),len(neighbors[w])
            assert sum((n*(i in neighbors[v])-a)*(n*(i in neighbors[w])-b)
                       for i in range(n)) == -n*a*b
        for subset in range(1 << n):
            y = subset.bit_count()
            if 2*y < n:
                continue
            inside = sum(((subset>>v)&(subset>>w)&1) for v,w in edges)
            outside = sum(((~subset>>v)&(~subset>>w)&1) for v,w in edges)
            cross = len(edges)-inside-outside
            # Common denominator 4y² for the two proposed costs, in edge units.
            cost1 = n*n*inside
            cost2 = 4*y*y*outside+(2*y-n)**2*inside+2*y*(2*y-n)*cross
            upper = n*n*(inside+outside)+len(edges)*n*(2*y-n)
            assert 2*min(cost1,cost2) <= upper
            # The two slopes cancel using mixing weight (2y−n)/(2y) + n/(4y).
            assert (4*y-n)*cost1+n*cost2 == 2*y*upper
            count += 1
# For fixed rho and J0 the derivative changes sign at h = 1/2 - 2J0/rho.
for i in range(1,50):
    density = F(i,100)
    for j in range(26):
        J = density*j/100
        h = F(1,2)-2*J/density
        assert density*(1+2*h) == 4*(J+density*h)
        assert (J+density*h)/(2*(1+2*h)**2) == density/(8*(1+2*h))
print("exact endpoint margin", margin, "verified graph cuts", count)
