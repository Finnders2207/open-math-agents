"""Exact character check using cyclotomic polynomials for orders dividing 18."""
from fractions import Fraction as F
from itertools import product

# A primitive 18th root z satisfies z^6=z^3-1.
zero=(0,)*6
one=(1,0,0,0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,b):
    c=[0]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    for k in range(10,5,-1):
        c[k-3]+=c[k];c[k-6]-=c[k]
    return tuple(c[:6])

roots=[one]
for _ in range(18):roots.append(mul(roots[-1],(0,1,0,0,0,0)))
assert roots[18]==one and len(set(roots[:18]))==18

def audit(moduli,steps):
    pts=list(product(*(range(a) for a in moduli)));n=len(pts);h=n//3
    def plus(p,q):return tuple((a+b)%m for a,b,m in zip(p,q,moduli))
    def neg(p):return tuple((-a)%m for a,m in zip(p,moduli))
    def phase(ch,p):return sum(a*b*(18//m) for a,b,m in zip(ch,p,moduli))%18
    def coeff(ch,items):return tuple(map(sum,zip(zero,*(roots[phase(ch,p)] for p in items))))
    steps=set(steps)
    assert steps=={neg(p) for p in steps} and all(plus(p,q) not in steps for p in steps for q in steps)
    ev={ch:coeff(ch,steps) for ch in pts}
    counted=least=0
    for chi in pts:
        if set(phase(chi,p) for p in pts)!={0,6,12}:continue
        A={p for p in steps if phase(chi,p)==0};B={p for p in steps if phase(chi,p)==6}
        seen=set();sums=[zero]*3
        for eta in pts:
            if eta in seen:continue
            seen.update((eta,plus(chi,eta),plus(chi,plus(chi,eta))))
            u=coeff(eta,A);v=coeff(eta,B);vbar=coeff(neg(eta),B)
            norm=mul(v,vbar)
            for i,z in enumerate((norm,mul(u,norm),mul(mul(v,v),v))):sums[i]=add(sums[i],z)
        assert sums==[(h*len(B),0,0,0,0,0),zero,zero]
        x,w=F(len(A),h),F(len(B),h)
        half={p:{0:2,6:1,12:0}[phase(chi,p)] for p in pts}
        cost=F(sum(half[p]*half[plus(p,s)] for p in pts for s in steps),8*h*h)
        assert cost==5*x/8+w/2
        # In exponent six all eigenvalues of inverse-closed graphs here are integers.
        # Nonsplit examples below are chosen to have integer spectra as well.
        if all(v[1:]==zero[1:] for v in ev.values()) and ev[chi][0]==min(v[0] for v in ev.values()):
            assert x<=w-3*w*w and cost<=F(27,160)
            least+=bool(steps)
        counted+=1
    return counted,least


def nonsplit_least_example():
    def multiply(x,y):
        v=0
        while y:
            if y&1:v^=x
            y>>=1;x<<=1
            if x&32:x^=37
        return v
    binary=sorted(x|(multiply(multiply(x,x),x)<<5) for x in range(1,32))
    inside=binary[:5]
    assert all((x^y) not in binary for x in binary for y in binary)
    def spectrum(steps,z):return sum((-1)**((s&z).bit_count()%2) for s in steps)
    # All old eigenvalues on E x Z9 are those from E x Z3 multiplied by three,
    # plus zeros from characters varying inside a Z9 -> Z3 kernel fiber.
    main=3*(len(inside)-len(binary))
    others=[0,3*(len(inside)+2*len(binary))]
    for z in range(1,1024):
        a,b=spectrum(inside,z),spectrum(binary,z)
        others.extend((3*(a+2*b),3*(a-b)))
    steps={(e,t) for t in range(9) for e in (inside if t%3==0 else binary)}
    steps.difference_update(((binary[0],1),(binary[0],8)))
    # Removal shifts the distinguished pair by +1, every eigenvalue by at most 2.
    assert main+1<min(others)-2
    h=3072
    x=F(sum(t%3==0 for e,t in steps),h)
    w=F(sum(t%3==1 for e,t in steps),h)
    assert 0<x<=w-3*w*w
    weight=(2,1,0)
    cost=F(sum(1024*weight[i%3]*weight[(i+t)%3] for i in range(9) for e,t in steps),8*(3*h)**2)
    assert cost==(5*x/8+w/2)/9 and cost<F(3,160)
    print('Nonsplit asymmetric 9216-vertex example, least eigenvalue',main+1,'half cost',cost)


if __name__=='__main__':
    assert __debug__
    count=least=0
    for moduli in ((2,3),(2,2,3),(2,3,3)):
        pts=list(product(*(range(a) for a in moduli)))
        def neg(p):return tuple((-x)%m for x,m in zip(p,moduli))
        allowed=[p for p in pts if any(x for x,m in zip(p,moduli) if m==2) and p<=neg(p)]
        for mask in range(1<<len(allowed)):
            steps={t for i,p in enumerate(allowed) if mask>>i&1 for t in (p,neg(p))}
            if any(tuple((x+y)%m for x,y,m in zip(p,q,moduli)) in steps for p in steps for q in steps):continue
            n,l=audit(moduli,steps);count+=n;least+=l
    # Explicit nonsplit Z18 example; the order-three quotient admits no section.
    for residues in ((1,17),(3,15),tuple(i for i in range(18) if i%2)):
        n,l=audit((18,),[(i,) for i in residues]);count+=n;least+=l
    print(count,'small character cases with exact cubic identities and half costs')
    nonsplit_least_example()
