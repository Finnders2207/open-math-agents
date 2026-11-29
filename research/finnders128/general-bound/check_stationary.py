"""Exact optimal half profiles and equal marginal deficits in two sharp examples."""
from fractions import Fraction as Q
from itertools import combinations

def audit(adj):
    n=len(adj)
    weight=Q(1,n)
    candidates=[]
    for subset in combinations(range(n),n//2):
        left=set(subset)
        outside=set(range(n))-left
        for pivot in (outside if n%2 else [None]):
            z=[weight if i in left else weight/2 if i==pivot else Q(0) for i in range(n)]
            d=[sum((z[j] for j in range(n) if adj[i][j]),Q(0)) for i in range(n)]
            cost=sum(a*b for a,b in zip(z,d))/2
            tau=d[pivot] if pivot is not None else min(d[j] for j in outside)
            if all(d[j]<=tau for j in left) and all(d[j]>=tau for j in outside):
                candidates.append((cost,tau,d))
    beta=min(c[0] for c in candidates)
    assert beta==Q(1,50)
    best=[(tau,d) for c,tau,d in candidates if c==beta]
    average_tau=sum(tau for tau,d in best)/len(best)
    for i in range(n):
        deficit=sum(max(Q(0),tau-d[i]) for tau,d in best)/len(best)
        assert deficit==average_tau/2-2*beta
    print(n,len(best),beta,average_tau,average_tau/2-2*beta)

audit([[((i-j)%5 in (1,4)) for j in range(5)] for i in range(5)])
v=list(combinations(range(5),2))
audit([[set(i).isdisjoint(j) for j in v] for i in v])
