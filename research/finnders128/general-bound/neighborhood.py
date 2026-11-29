"""Generate a rational partition certifying the two neighborhood-removal profiles."""
from fractions import Fraction as Q
from pathlib import Path
import json
def completion(x):
    return x*(Q(1,2)-x)/2 + max(0,Q(3,4)-2*x)**2/2

def witness(l,r,u,v,t):
    if r==1:return None
    c=(l+r)/2
    m=(u+v)/2
    k=(m-4*c*c*t)/(1-c)
    # At each center one of the two concave degree quadratics is tangent.
    la=8*t*(1-2*m)-4*m
    lb=k-4*m
    for lam in [lb,la,(la+lb)/2,(la+3*lb)/4,(3*la+lb)/4]:
        lam=Q(round(lam*10**7),10**7)
        if lam>0:continue
        def ok(mu):
            h=(mu-4*l*l*t)/(1-r)
            return (mu-4*t+2*lam*mu+(8*t-lam)**2/(4*(1+4*t))<=0
                    and 2*lam*mu+(h-lam)**2/4<=0)
        if ok(u) and ok(v):return str(lam)
    return None

def certify(i,t):
    def box(l,r,u,v,depth):
        lam=witness(l,r,u,v,t)
        if lam is not None:return lam
        if depth==0:return None
        w=(u+v)/2
        a=box(l,r,u,w,depth-1)
        if a is None:return None
        b=box(l,r,w,v,depth-1)
        return None if b is None else [a,b]
    def region(l,r):
        j=i if l<Q(3,4) else min(i,i+completion(1-Q(1,2)/l)-t)
        u,v=4*t,4*r*r*j
        if v<=u:return 0
        data=box(l,r,u,v,5)
        if data is not None:return {'mu':data}
        if r-l<Q(1,2**32):raise ValueError(float(l))
        m=(l+r)/2
        return [region(l,m),region(m,r)]
    return [region(Q(1,2),Q(3,4)),region(Q(3,4),Q(33,40))]

if __name__=='__main__':
    for I,T in [(Q(2,47),Q(12513,500000)),(Q(1601,40000),Q(24010001,1000000000)),(Q(1,25),Q(3,125))]:
        data=certify(I,T)
        out=Path(__file__).with_name(f'partition-{T.numerator}-{T.denominator}.json')
        out.write_text(json.dumps(data,separators=(',',':'))+'\n')
        print(I,T,out.stat().st_size,flush=True)
