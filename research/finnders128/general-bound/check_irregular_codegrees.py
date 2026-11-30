"""Exact checks of the mass inequality and irregular rooted trials on small graphs."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def check_graph(parts, edges, rng):
    n=sum(map(len,parts))
    vertices=range(n)
    def cost(f):
        return sum(f[i]*f[j] for i,j in edges)/n**2
    def average(values):
        return sum(values,F(0))/len(values)
    E=F(len(edges),n*n)
    B=min(F(sum(i in half and j in half for i,j in edges),n*n) for half in combinations(vertices,n//2))
    for _ in range(16):
        weights=[F(rng.randrange(9),8) for _ in vertices]
        u=average(weights)-F(1,2)
        assert cost(weights)-4*B*u+(2*E-8*B)*max(0,-u)-4*B*u*u>=B
    adj=[[False]*n for _ in vertices]
    for i,j in edges:
        adj[i][j]=adj[j][i]=True
    cross_edges=[(i,j) for i,j in edges if not any(i in part and j in part for part in parts)]
    M=F(max(map(sum,adj)),n)
    passed=0
    for i in range(3):
        A,C1,C2=(parts[(i+j)%3] for j in range(3))
        a,b,c=(F(len(part),n) for part in (A,C1,C2))
        def moments(P,Q):
            deg=[F(sum(adj[v][w] for w in Q),len(Q)) for v in P]
            mean=average(deg)
            return mean,average([abs(d-mean) for d in deg])
        x,e1=moments(A,C1); y,e2=moments(A,C2); z,_=moments(C1,C2)
        _,e3=moments(C1,A); _,e4=moments(C2,A)
        m=b*x+c*y; mu=b*x*x+c*y*y; s=(F(1,2)-m)/a
        if not (0<s<1 and 0<mu<M and 0<z<1):continue
        slope=min(s/(M-mu),(1-s)/mu)
        if a*slope*max(x,y)>1:continue
        coef=4*a*slope*b*c*x*y/(1-z)
        variance=4*b*c*x*x*y*y*z/(1-z)
        nominal=(F(1,2)-m)*mu-a*slope*variance
        repair=2*E-8*B
        def row(part,edge):return coef*z/2+repair*part*(1-a*slope*edge)/2
        def column(part,other):return coef*other+a*part*(max(0,s-slope*mu+4*B*slope)+repair*slope)/2
        upper=nominal+row(b,x)*e1+row(c,y)*e2+column(b,y)*e3+column(c,x)*e4
        values=[]
        for v in A:
            weights=[F(adj[v][t] and t not in A) for t in vertices]
            for u in A:
                ell=F(sum(adj[v][t]*adj[u][t] for t in vertices if t not in A),n)
                weights[u]=s+slope*(mu-ell)
            assert min(weights)>=0 and max(weights)<=1
            off=average(weights)-F(1,2)
            cross=sum(weights[t]*weights[w] for t,w in cross_edges)/n**2
            internal=F(sum(t in A and w in A for t,w in edges),n*n)
            assert cost(weights)<=cross+internal
            values.append(cross-4*B*off+repair*max(0,-off))
        assert B<=average(values)+internal and average(values)<=upper
        passed+=1
    return passed, int(B>0)


def main():
    gamma=F(640,641)
    assert gamma*(1+F(1,1000)/(2*F(8,25)))==1
    assert gamma*F(8,25)>F(319,1000)
    loss=(F(57,100)*(1+2*F(681,1000))/3+F(2,5)**2)*F(3,4000)
    assert F(39,2000)/gamma+loss==F(15989643,800000000)<F(1,50)
    rng=Random(128)
    # Petersen vertices are the two-subsets of a five-set. Color by first
    # available distinguished element, with the remaining three pairs in color 3.
    pairs=list(combinations(range(5),2)); parts=[[],[],[]]
    for i,p in enumerate(pairs):parts[0 if 0 in p else 1 if 1 in p else 2].append(i)
    base=[(i,j) for i,j in combinations(range(10),2) if set(pairs[i]).isdisjoint(pairs[j])]
    checks=positive=0
    for run in range(120):
        edges=[e for e in base if rng.randrange(7)!=0]
        coloring=[list(part) for part in parts]
        if run%2:
            coloring[1].append(coloring[0].pop())
        x,y=check_graph(coloring,edges,rng);checks+=x;positive+=y
    assert checks and positive
    print('irregular rooted trials',checks,'positive minimum graphs',positive,'variable-mass profiles',120*16)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
