from fractions import Fraction as F
from itertools import combinations, product

T=F(1,50)
# Kneser representations have uniform independent-set coverage. Every choice of
# two ground-set colors gives a concrete bipartite union.
checks=0
for size,rank in [(4,1),(8,2),(9,4),(11,4)]:
    vertices=list(combinations(range(size),rank))
    sets=list(map(frozenset,vertices))
    edges=[(i,j) for i,j in combinations(range(len(sets)),2) if sets[i].isdisjoint(sets[j])]
    # Permutation symmetry reduces the two samples to equal / distinct colors.
    p=F(rank,size)
    mass=edge_mass=F(0)
    for pair,prob in [((0,0),F(1,size)),((0,1),1-F(1,size))]:
        sel={i for i,v in enumerate(sets) if v.intersection(pair)}
        mass+=prob*F(len(sel),len(sets))
        edge_mass+=prob*F(sum(i in sel and j in sel for i,j in edges),len(sets)**2)
    rho=F(2*len(edges),len(sets)**2)
    assert mass==2*p-p*p and edge_mass==rho*p*p
    checks+=1
for j,h,cross in product([F(0),F(1,64),F(1,32)],repeat=3):
    rho=2*(j+h+cross)
    for m in [F(0),F(2,7),F(3,8),F(49,100)]:
        c=1/(2*(1-m))
        left,right=c*c*h,j+(1-c)*cross+(1-c)**2*h
        assert min(left,right)<=c*c*j+c*(1-c)*rho/2
p=F(9,40)
assert 8*T*(1-p)**4/(1-2*p)**2==F(923521,4840000)>F(19,100)
p=F(1,4)
assert 8*T*(1-p)**4/(1-2*p)**2==F(81,400)>F(1,5)
print("verified union masses on",checks,"Kneser graphs, profile costs and density endpoints")
