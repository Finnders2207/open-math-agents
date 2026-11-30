"""Exact three-color subset game, lower examples and partial-core trials."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb

PAIRS = ((0, 1), (0, 2), (1, 2))


def coefficient(p):
    if p <= F(1,3):
        return F(0)
    if p <= F(3,5):
        return p-F(1,3)
    return max(p-F(1,3), 1-8*p*(1-p)/(1+p)**2)


def trials(a, p):
    out = set()
    for order in permutations(range(3)):
        left = p
        f = [F(0)]*3
        for i in order:
            mass = min(left, a[i])
            f[i] = mass/a[i]
            left -= mass
        assert left == 0
        out.add(tuple(f[i]*f[j] for i,j in PAIRS))
    return sorted(out)


def det(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))


def optimum(a, p):
    # Maximize z over edge weights x,y,1-x-y by enumerating vertices.
    cuts = [(F(-1),0,0,0),(0,F(-1),0,0),(1,1,0,1)]
    for x,y,w in trials(a,p):
        cuts.append((w-x,w-y,1,w))
    best = F(0)
    for rows in combinations(cuts,3):
        A,B,C,D = zip(*rows)
        denom = det(A,B,C)
        if not denom:
            continue
        x,y,z = F(det(D,B,C),denom), F(det(A,D,C),denom), F(det(A,B,D),denom)
        if z>best and all(i*x+j*y+k*z<=v for i,j,k,v in cuts):
            best = z
    return best


def check():
    polynomial = [-4,16,-12,-16,17]
    lo, span = F(1,2), F(1,8)
    shifted = [sum(polynomial[j]*comb(j,i)*lo**(j-i)*span**i for j in range(i,5))
               for i in range(5)]
    assert [sum(F(comb(i,j),comb(4,j))*shifted[j] for j in range(i+1)) for i in range(5)] == [
        F(1,16),F(5,64),F(17,256),F(37,1024),F(1,4096)]
    tested = 0
    for n in (7,11,16,21):
        for a in range(1,n):
            for b in range(1,a+1):
                c = n-a-b
                if not 0<c<=b:
                    continue
                mass = tuple(F(i,n) for i in (a,b,c))
                for p in (F(1,3), F(2,5), F(1,2), F(7,12), F(5,8), F(2,3), F(3,4), F(9,10)):
                    assert optimum(mass,p) <= coefficient(p), (mass,p)
                    tested += 1
    for i in range(1,100):
        p=F(i,100)
        values=[sum(row)/3 for row in trials([F(1,3)]*3,p)]
        best=min(values)
        if F(3,5)<=p<1:
            t=1-p
            c=t/2
            m=1-c
            f=(2*p-m)/m
            x=(m-t)/(f*m+t)
            weights=(x,(1-x)/2,(1-x)/2)
            assert all(w>=0 for w in weights)
            best=max(best,min(sum(v*w for v,w in zip(row,weights)) for row in trials([m/2,m/2,c],p)))
        assert best==coefficient(p)
    # Verify the four advertised lower endpoints by avoiding rounded roots.
    for m,lower in [(F(43,50),F(20518,100000)),(F(9,10),F(21369,100000)),
                    (F(19,20),F(22580,100000)),(F(49,50),F(23403,100000))]:
        u=1/(25*lower)
        assert m*u**2+(F(3,2)-2*m/3)*u >= F(1,2)-m/3
    print(tested,'exact three-color games; 99 matching sharpness checks; four coverage thresholds')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check()
