"""Exact rational cover for the complementary half, at the middle-density cutoff."""
from fractions import Fraction as Q
from pathlib import Path
import json
from neighborhood import completion,certify
I=Q(2,47);R=Q(3197,10000)

root=Path(__file__).resolve().parent

def works(l,r,j0,j1,T):
    a=1-l;b=1-r
    if b==0:return False
    y=1/(2*l);z=1/(2*r);M=2*r-1
    C=l*I-j0+a*R/2
    if C+a*a*j1<=T:return True
    p=8*l*l*j0;P=8*r*r*j1
    if p<=a:return False
    field_low=max(0,(T-I+j0-a*a*j1)/(y*y*a))
    k=min(Q(1),l/M)
    if field_low<M:k=min(k,b/(M-field_low))
    delta=4*r*r*((2*r-1)*j1-T)/b
    if delta<=0:return True
    den=1-P*a/(4*l*(p-a))-delta/(4*l*l*(p-a))
    if den<=0:return False
    V=P*delta/den
    W=(C+a*a*j1-T)/(z*z*(k-k*k/2))
    D=(min(M,(R/2-j0)/(z*z*l))+a)*a*a/(4*p*p*(p-a))
    margin=T-C-y*y*D*V
    return margin>=0 and margin**2>=(y*y*a/p)**2*V*W

def run(T):
    def cell(l,r):
        # The exact linear removal lemma holds throughout c>=33/40.
        assert 8*T>=4*Q(7,40)*Q(33,40)/(4-5*Q(7,40))
        lo=T/(2*r-1)
        hi=min(I,I+completion(1-1/(2*l))-T)
        if lo>=hi:return 0
        for cuts in (1,2,4,8,16):
            if all(works(l,r,lo+(hi-lo)*i/cuts,lo+(hi-lo)*(i+1)/cuts,T) for i in range(cuts)):return cuts
        if r-l<Q(1,2**26):raise ValueError(float(l))
        m=(l+r)/2
        return [cell(l,m),cell(m,r)]
    prefix=certify(I,T)
    proof=cell(Q(33,40),Q(1))
    path=root/f'covariance-{T.numerator}-{T.denominator}.json'
    path.write_text(json.dumps([prefix,proof],separators=(',',':'))+'\n')
    print(T,path.stat().st_size,flush=True)

if __name__=='__main__':
    for t in [Q(1,40),Q(24999,1000000),Q(4999,200000)]:run(t)
