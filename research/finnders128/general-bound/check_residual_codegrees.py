from fractions import Fraction as F
from itertools import combinations

def verify(adj, regular=False):
    n=len(adj);rhos=F(sum(map(len,adj)),n*n)
    gsum=jsum=edges=0
    c=[[len(a&b) for b in adj] for a in adj]
    allv=set(range(n))
    for x in range(n):
        for y in adj[x]:
            A,B=adj[x],adj[y]
            assert not A&B
            R=allv-A-B
            if not R or max(len(A),len(B))*2>=n:continue
            p=(F(n,2)-len(A))/len(R)
            j=sum(len(adj[v]&B) for v in A)
            z={v:((1-p)*c[x][v]-p*c[y][v])/n for v in R}
            mu=sum(z.values())/len(R)
            f={v:z[v]-mu for v in R}
            V=sum(v*v for v in f.values())/n
            t=F(1,5)
            if any(t*abs(v)>min(p,1-p) for v in f.values()):continue
            h=[F(v in A) if v not in R else p-t*f[v] for v in range(n)]
            assert sum(h)==F(n,2)
            def cost(h):return sum(h[v]*h[w] for v in range(n) for w in adj[v])/(2*n*n)
            base=p*(1-p)*(rhos/2-F(j,n*n))
            Q=sum((f[u]*f[v] for u in R for v in adj[u]&R),F(0))/(n*n)
            assert (1-p)*cost(h)+p*cost([1-a for a in h])==base-t*V+t*t*Q/2
            if regular:
                assert not mu
                edges+=1;jsum+=j
                gsum+=sum((c[x][v]-c[y][v])**2 for v in R)
    if regular and edges:
        d=rhos
        c4=F(sum(i*i for row in c for i in row),n**4)
        k=F(sum(i**3 for row in c for i in row),n**5)
        c5=F(sum(c[x][v]*c[y][v] for x in range(n) for y in adj[x] for v in range(n)),n**5)
        assert F(jsum,edges*n*n)==c4/d
        assert F(gsum,edges*n**3)==2*(c4-(c5+k)/d)

for n in range(1,6):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        adj=[set() for _ in range(n)]
        for b,(i,j) in enumerate(pairs):
            if mask>>b&1:adj[i].add(j);adj[j].add(i)
        if any(adj[i]&adj[j] for i,j in pairs if j in adj[i]):continue
        verify(adj, len(set(map(len,adj)))==1)
for n,gens in ((12,[2,3,-2,-3]),(13,[1,3,-1,-3]),(17,[1,3,5,-1,-3,-5]),(5,[1,-1])):
    adj=[{(i+a)%n for a in gens} for i in range(n)]
    verify(adj,True)
    if n==12:
        A,B=adj[0],adj[3]
        h=[1 if i in A else 0 if i in B else F(1-len(adj[i]&A)+len(adj[i]&B),2) for i in range(n)]
        assert set(h)=={0,1} and sum(h)==6
        assert sum(h[i]*h[j] for i,j in combinations(range(n),2) if j in adj[i])==2
        neutral=[1 if i in A else 0 if i in B else F(1,2) for i in range(n)]
        assert sum(neutral[i]*neutral[j] for i,j in combinations(range(n),2) if j in adj[i])==F(7,2)
print("finite rooted costs, cycle corrections and the two-edge example verified")
