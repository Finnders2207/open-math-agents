"""Replay sparse-half certificates for the 64-class quotients using integers."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import json

TYPES = [(8,), (4,2), (2,2,2)]


class Case:
    def __init__(self, orders, r):
        self.kernel = list(product(*(range(n) for n in orders)))
        self.points = list(product(range(8),range(8)))
        self.add = [[self.kernel.index(tuple((a+b)%n for a,b,n in zip(x,y,orders)))
                     for y in self.kernel] for x in self.kernel]
        self.neg = [row.index(0) for row in self.add]
        complement = set(range(8))
        misses_diff = complement - {self.add[i][self.neg[j]] for i in r for j in r}
        misses_sum = complement - {self.add[i][j] for i in r for j in r}
        self.valid = len(misses_diff)==len(misses_sum)==1
        if not self.valid:
            return
        u, v = misses_diff.pop(), self.neg[misses_sum.pop()]
        main = {(0,u),(2,v),(6,self.neg[v])} | {(3,i) for i in r} | {(5,self.neg[i]) for i in r}
        forbidden={self.plus(a,b) for a in main for b in main}
        assert not main & forbidden
        allowed = main | {p for p in self.points if p[0] in (1,4,7) and p not in forbidden}
        self.orbits = sorted({min(p,self.minus(p)) for p in allowed})
        self.ids={p:self.orbits.index(min(p,self.minus(p))) for p in allowed}
        self.allowed=sorted(allowed)
        self.rows=[]
        def row(terms, cap):
            entries=[0]*len(self.orbits)
            for p in terms: entries[self.ids[p]]+=1
            self.rows.append((entries,cap))
        # Coordinates are densities in units of the size of a subcell.
        for p in self.orbits: row([p],1)
        row([p for p in allowed if p[0]==1],1)
        row([p for p in allowed if p[0]==4],4)
        for step in sorted(main):
            for p in self.allowed:
                q=self.plus(p,step)
                if q in allowed: row([p,q],1)

    def plus(self,p,q):
        return ((p[0]+q[0])%8,self.add[p[1]][q[1]])

    def minus(self,p):
        return ((-p[0])%8,self.neg[p[1]])

    def costs(self,mask):
        def sign(p):return mask >> (8*p[0]+p[1]) & 1
        assert sum(map(sign,self.points))==32
        out=[0]*len(self.orbits)
        for p in self.allowed:
            out[self.ids[p]]+=sum(sign(v)==sign(self.plus(v,p)) for v in self.points)
        return out


def cases():
    for ns in TYPES:
        seen=set()
        for r in combinations(range(8),4):
            case=Case(ns,r)
            if not case.valid:continue
            key=min(tuple(sorted(case.add[a][b] for b in r)) for a in range(8))
            if key in seen:continue
            seen.add(key)
            yield '-'.join(map(str,ns))+':'+''.join(map(str,r)),case


def replay():
    certs=json.loads(Path(__file__).with_name('eight-quotient-certificates.json').read_text())
    found=set();max_bound=0
    for key,case in cases():
        found.add(key);cert=certs[key];nc=len(case.orbits)
        lhs=[F(0)]*nc; rhs=[F(0)]*nc; price=0; mass=0
        for bits,mult in cert['cuts']:
            w=F(mult);assert w>0
            costs=case.costs(int(bits,16)); mass+=w
            lhs=[a+w*b for a,b in zip(lhs,costs)]
        for idx,mult in cert['bounds']:
            w=F(mult);assert w>0
            coeff,cap=case.rows[idx];price+=w*cap
            rhs=[a+w*b for a,b in zip(rhs,coeff)]
        assert mass==1 and all(a<=b for a,b in zip(lhs,rhs))
        # Same-sign fraction divides by 64; each subcell contains n/64
        # possible steps; regularity and balance divide by 4 once more.
        bound=price/(64*64*4)
        assert bound<=F(1,50),(key,bound)
        max_bound=max(bound,max_bound)
    assert found==set(certs)
    print(len(found),'period-eight cases verified; largest certificate bound:',max_bound)


if __name__=='__main__':
    replay()
