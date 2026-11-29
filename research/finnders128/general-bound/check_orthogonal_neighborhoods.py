"""Exact scalar intervals and direct counts for integer realizations of tail columns."""
from fractions import Fraction as F
from itertools import combinations, product

from check_three_unequal import rows


def k(x):
    return x*(1-x)


def f(x):
    return (1-x)*(x/24+F(1,60))


def slope(x):
    return F(2,3)*(F(3,5)-x)/k(x)


def d(x):
    return F(2,3)-F(4,25)/k(x)


def scalar():
    expected = [F(3671653,2589327360),F(168481,110576640),F(1533491,655835136),F(143,36480)]
    for i,gap in enumerate(expected):
        u = F(2,5)+F(i,40)
        v = u+F(1,40)
        for x in (u,v):
            assert d(x)==slope(x)*(x-F(2,5))
            assert F(1,50)-f(x)==(x-F(2,5))*(x-F(1,5))/24
        E = slope(u)*(F(1,2)+6*d(v))/(F(2,3)-4*d(v)-F(2,25))*(k(v)*(F(1,16)+5*v/32)-f(v))
        assert (u-F(1,5))/24-E==gap>0
    assert sum(F(t,25)**2 for t in (9,9,6,1))==F(199,625)<F(8,25)
    assert all(20*(j==0)<=(j-4)*(j-5) for j in range(16))
    assert (F(135,8)-9*F(15,4)+20)/20==F(5,32)


def tail_counts():
    checked = 0
    for heavy in range(1,7):
        for light in range(heavy+1):
            n = 4*(heavy+light)
            h = F(heavy-light,n)
            R = F(1,16)+1/(32*(F(1,4)+h))
            # Entries count actual + signs in each X signature class.
            for minus in product(range(light+1),repeat=4):
                # Orthogonality to the leading tests makes the four differences
                # of signed integrals equal. Balance fixes that difference.
                s = 2*light-sum(minus)
                if (heavy-light+s)%2:
                    continue
                plus = [m+(heavy-light+s)//2 for m in minus]
                if min(plus)<0 or max(plus)>heavy:
                    continue
                assert sum(plus)+sum(minus)==n//2
                for i in range(3):
                    count=sum(a if row[i]==1 else b for a,b,row in zip(plus,minus,rows))
                    assert count==n//4
                for anchor,trim in product(range(4),repeat=2):
                    if anchor==trim:
                        continue
                    positive=minus[anchor]+sum(plus)-plus[anchor]-F(heavy-light,heavy)*plus[trim]
                    assert max(positive,F(n,2)-positive)/(2*n)<=R, (heavy,light,minus,plus,anchor,trim,positive,R)
                    checked += 1
    return checked


def petersen():
    vertices = list(combinations(range(5),2))
    edges = [(a,b) for a,b in combinations(range(10),2) if set(vertices[a]).isdisjoint(vertices[b])]
    optimal_edges = set()
    minimum = len(edges)
    for half in combinations(range(10),5):
        induced = {(a,b) for a,b in edges if a in half and b in half}
        minimum = min(minimum,len(induced))
        if len(induced)==2:
            optimal_edges.update(induced)
    assert len(optimal_edges)==len(edges)==15
    return minimum


if __name__=='__main__':
    assert __debug__
    scalar()
    assert petersen()==2
    print('4 rational intervals,',tail_counts(),'tail edge-count checks, Petersen minimum 2')
