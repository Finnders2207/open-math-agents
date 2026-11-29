"""Verify the actual half constructions on elementary binary groups times Z/3."""
from itertools import product,combinations
from fractions import Fraction as F


def audit(a):
    h=2**a
    vertices=list(product(range(h),range(3)))
    n=3*h
    classes=[[(i,0)] for i in range(1,h)]+[[(i,1),(i,2)] for i in range(1,h)]
    cos6=[2,1,-1,-2,-1,1]
    tests=ternary=six=dense=0
    for mask in range(1,1<<len(classes)):
        steps=set(v for k,c in enumerate(classes) if mask>>k&1 for v in c)
        if any((i^j,(s+t)%3) in steps for (i,s),(j,t) in product(steps,repeat=2)):
            continue
        def phase(ch,v):
            return (3*((ch[0]&v[0]).bit_count()%2)+2*ch[1]*v[1])%6
        eigen={ch:sum(cos6[phase(ch,v)] for v in steps) for ch in vertices}
        bottom=min(eigen.values())
        def edges(half):
            return sum((i^j,(s-t)%3) in steps for (i,s),(j,t) in combinations(half,2))
        def good(half):
            assert len(half)==n//2 and 50*edges(half)<=n**2
        for ch,ev in eigen.items():
            if ev!=bottom:continue
            tests+=1
            if ch[1]==0:
                good([v for v in vertices if phase(ch,v)==0])
            elif ch[0]==0:
                ternary+=1
                x0=F(sum(t==0 for i,t in steps),h)
                x1=F(sum(t==1 for i,t in steps),h)
                if x0>=F(2,25):
                    assert 50*(5*x0/8+x1/2)<=9
                else:
                    b={i for i,t in steps if t==1}
                    chosen=min(range(1,h),key=lambda c:sum((c&i).bit_count()%2==0 for i in b))
                    good([v for v in vertices if (v[0]&chosen).bit_count()%2==0])
            else:
                six+=1
                masses=[F(sum(phase(ch,v)==j for v in steps),n//6) for j in range(6)]
                interval=[v for v in vertices if phase(ch,v)<3]
                assert edges(interval)==(n//6)**2*(3*masses[0]/2+2*masses[1]+masses[2])
                if masses[2]-masses[1]<=F(9,25) or masses[0]==masses[1]==0:
                    good(interval)
                else:
                    dense+=1
                    for z in range(1,h):
                        if all((z&i).bit_count()%2 for i,t in steps if phase(ch,(i,t)) in (0,2,4)):
                            cuts=[[v for v in vertices if ((z&v[0]).bit_count()+k*phase(ch,v))%2==0] for k in (0,1)]
                            good(min(cuts,key=edges))
                            break
                    else:raise AssertionError('missing binary character')
    return tests,ternary,six,dense


if __name__=='__main__':
    print('Least characters, ternary, order six, dense order-six branch:')
    for rank in (1,2,3):
        print(rank,audit(rank))


def extra_checks():
    # Construct a ternary least character in a connected example.
    # The polynomial X^5+X^2+1 defines the field with 32 elements.
    def mul(x,y):
        out=0
        while y:
            if y&1:out^=x
            y>>=1;x<<=1
            if x&32:x^=37
        return out
    b={x|(mul(mul(x,x),x)<<5) for x in range(1,32)}
    assert len(b)==31 and not ({u^v for u in b for v in b}&b)
    spectrum=[sum((-1)**((u&v).bit_count()%2) for v in b) for u in range(1024)]
    # Two off-diagonal step layers and no inside steps.
    assert min(2*min(spectrum),-max(spectrum))==-31
    assert spectrum.count(31)==1 and 2*min(spectrum)>-31
    # Exercise the dense sixth-character branch on a sliced graph independently of leastness.
    group=list(product(range(6),range(4)))
    steps={(i,b) for i in (0,2,4) for b in (1,3)}|{(3,0)}
    assert not ({((i+j)%6,b^c) for i,b in steps for j,c in steps}&steps)
    n=len(group)
    for k in (0,1):
        H=[(i,b) for i,b in group if (b+k*i)%2==0]
        e=sum(((i-j)%6,b^c) in steps for (i,b),(j,c) in combinations(H,2))
        assert 50*e<=n*n
    print('Genuine ternary least eigenvalue on 3072 vertices and the dense-slice cut verified')


if __name__=='__main__':
    extra_checks()
