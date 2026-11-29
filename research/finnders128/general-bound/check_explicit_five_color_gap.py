"""Exact constants for the quantitative five-color proof and its finite exchange."""
from fractions import Fraction as F
from itertools import combinations

epsilon = F(1,10**140)
eta = F(1,10**66)
T = F(1,50)
E = F(1,10)

def constants():
    assert (T+5*epsilon) <= 4*(F(1,2)+100*epsilon)**2*(T-epsilon)
    assert (3*(E+epsilon)-15*(T-101*epsilon))/(T-101*epsilon)<90000*epsilon
    assert 3*1125*F(1,10**70)+5*epsilon < eta
    assert 30*(T+eta/5)-29*(T-eta) <= T+35*eta
    assert 216*eta + F(725,5)*eta == 361*eta
    assert F(1,5)-4*361*10000*eta >= F(19,100)
    b = F(9,25)
    assert 4*(T-eta)*(1-b)**2-(E+eta)*(1-2*b) >= F(45,10000)
    assert 2*F(45,10000)/b == F(1,40)
    assert F(4,5)-18*F(1,40) < b
    floor = F(19,100)*F(1,1000)**18
    assert floor > F(1,10**55)
    lower,upper = F(1497,10000),F(1503,10000)
    sq = F(818,10000)
    assert (lower-F(1,1000))**2/(3*b/4) > sq
    assert F(499,10000) + F(1,10)*sq/upper > F(104,1000)
    assert F(1,10)+2166*eta/lower < F(1001,10000)
    assert lower-F(1,10) > F(4,100)
    assert F(3,1000)*min(floor,F(4,100)) > 3001*eta
    print("All rational error and exchange margins verified.")

def exchange(cycle, steps):
    # The five colors are copies of the same regular triangle-free graph.
    vertices = [(i,j) for i in range(5) for j in range(cycle)]
    edges = [(v,w) for v,w in combinations(vertices,2) if v[0]!=w[0]
             and (v[1]-w[1])%cycle in steps]
    nbr = {v:set() for v in vertices}
    for v,w in edges:
        nbr[v].add(w); nbr[w].add(v)
    assert all(nbr[v].isdisjoint(nbr[w]) for v,w in edges)
    n = len(vertices)
    S = {v for v in vertices if v[0]==0}
    L = set(vertices)-S
    rounds = 0
    while True:
        h = {v:F(len(S & nbr[v]),len(S)) for v in vertices}
        D = {v for v in vertices if h[v]>=F(1,1000)}
        assert D <= L
        if len(D)<=F(9,25)*n:
            break
        u = max(sorted(D),key=lambda v:len(nbr[v]&L))
        assert len(nbr[u]&L)*40>=n
        S.intersection_update(nbr[u]);L.difference_update(nbr[u])
        assert S and all(nbr[v] <= L for v in S)
        rounds+=1
    omitted = max(range(1,5),key=lambda j:sum(v[0]==j for v in D))
    rem = {v for v in vertices if v[0] not in (0,omitted)}
    root = max(sorted(S),key=lambda x:sum(h[v] for v in nbr[x]&rem))
    U = nbr[root]&rem
    transfer = min(F(len(S)),F(n,25),len(U)-F(n,10))
    def cost(moved):
        w={v:(1-F(moved,len(S)) if v in S else 1) if v[0] in (0,omitted)
           else (F(n,10)+moved)/len(U) if v in U else 0 for v in vertices}
        assert sum(w.values())==F(n,2) and all(0<=p<=1 for p in w.values())
        return sum(w[v]*w[z] for v,z in edges)/n**2
    before,after=cost(0),cost(transfer)
    assert after<before
    print('order',n,'restrictions',rounds,'survivors',len(S),'cost',before,'to',after)
if __name__=='__main__':
    if not __debug__: raise SystemExit('Run with assertions enabled.')
    constants()
    exchange(8,{1,7})
    exchange(16,{1,5,11,15})
