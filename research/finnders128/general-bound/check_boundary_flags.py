"""Independent exact verification from labeled graphs, with no optimizer or dependencies."""
import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import lcm


def triangle_free_labeled(n):
    masks=[0]
    for k in range(n):
        next_masks=[]
        for g in masks:
            for nbr in range(1<<k):
                if any((nbr>>j)&1 and ((g>>(j*(j-1)//2))&nbr&((1<<j)-1))
                       for j in range(k)):
                    continue
                next_masks.append(g | (nbr<<(k*(k-1)//2)))
        masks=next_masks
    return masks


def check(path):
    data=json.load(open(path))
    assert not data.get('regular',False)
    n=data['n']
    lo,hi=F(data['lo']),F(data['hi'])
    assert 0<=lo<=hi<=F(1,2) and hi>=F(4,25)
    s=hi-F(4,25)
    L=F(2,25)-s*s/F(8,25)
    tables=defaultdict(lambda:defaultdict(F))
    paired=defaultdict(lambda:defaultdict(F))
    total_weight=0
    for spec,w in data['terms']:
        assert type(w) is int and w>0
        total_weight+=w
        kind,k,t,*args=spec
        assert 0<=t<(1<<(k*(k-1)//2))
        assert 0<=k<=n-2
        if kind=='pair':
            assert k+4<=n
            v=dict(args[0])
            for a,x in v.items():
                for b,y in v.items():paired[k,t][a,b]+=F(w*x*y,22500)
            continue
        tab=tables[k,t]
        for p in range(1<<k):
            for q in range(1<<k):
                for e in (0,1):
                    if kind=='lo': coeff=e-lo
                    elif kind=='hi': coeff=hi-e
                    elif kind=='psd': coeff=F(args[0][p]*args[0][q],22500)
                    elif kind=='bip':
                        i,j=args
                        coeff=s-2*e*((p>>i)&1)*((q>>j)&1)
                    elif kind=='omit':
                        bit=1<<args[0]
                        coeff=(e-F(4,25))*int(not ((p|q)&bit))
                    elif kind in ('cut','imb'):
                        same=(p in args[0])==(q in args[0])
                        if kind=='cut':coeff=e*same-L
                        else:
                            a=F(args[1])
                            assert a>0
                            coeff=e*same-F(2,25)+s*a-(F(8,25)-s/a)*F(1 if same else -1,4)
                    elif kind in ('rcut','rimb','rbip'):
                        assert F(4,25)<=hi<=F(49,250)
                        kpart=12
                        vgain=(F(4,25)-F(1,kpart))/(kpart-1)
                        if kind=='rbip':
                            i,j=args
                            mvar=F(3,50)-F(1,16*kpart)
                            coeff=s-4*vgain*mvar-2*e*((p>>i)&1)*((q>>j)&1)
                        else:
                            base=F(2,25)-vgain/(8*kpart)
                            slope=s-vgain/2+vgain/(4*kpart)
                            curve=F(8,25)-vgain/(2*kpart)
                            assert slope>=0 and curve>0
                            same=(p in args[0])==(q in args[0])
                            product=1 if same else -1
                            inside=e*same
                            a=F(args[1]) if kind=='rimb' else F(0)
                            assert kind!='rimb' or a>0
                            if not a:
                                coeff=inside-base+slope*slope/curve
                            else:
                                coeff=inside-base+slope*a-(curve-slope/a)*F(product,4)
                    else: raise ValueError(kind)
                    tab[p,q,e]+=w*coeff
    units=lcm(*(v.denominator for group in (tables,paired) for tab in group.values() for v in tab.values()))
    for group in (tables,paired):
        for key,tab in list(group.items()):
            group[key]={key2:int(v*units) for key2,v in tab.items()}
    sizes=sorted({k for k,t in (*tables,*paired)})
    def labeled_value(g):
        value=0
        def edge(i,j):return (g>>(j*(j-1)//2+i))&1
        for k in sizes:
            t=g&((1<<(k*(k-1)//2))-1)
            key=k,t
            def pat(i):return (g>>(i*(i-1)//2))&((1<<k)-1)
            if key in tables:value+=tables[key][pat(k),pat(k+1),edge(k,k+1)]
            if key in paired:
                def flag(i,j):
                    a,b=sorted((pat(i),pat(j)))
                    return 2*((b<<k)+a)+edge(i,j)
                value+=paired[key].get((flag(k,k+1),flag(k+2,k+3)),0)
        return value
    labels=set(triangle_free_labeled(n))
    label_count=len(labels)
    pairs=[(i,j) for j in range(n) for i in range(j)]
    relabel=[[1<<(max(a,b)*(max(a,b)-1)//2+min(a,b)) for i,j in pairs
              for a,b in [(perm[i],perm[j])]] for perm in permutations(range(n))]
    worst=None; types=0
    while labels:
        g=min(labels)
        ones=[i for i in range(len(pairs)) if (g>>i)&1]
        orbit={sum(perm[i] for i in ones) for perm in relabel}
        assert orbit<=labels
        value=F(sum(map(labeled_value,orbit)),len(orbit)*units*total_weight)
        assert value<0,(g,value)
        worst=value if worst is None else max(worst,value)
        types+=1
        labels.difference_update(orbit)
    print(path,'all graphs', 'density',lo,hi,'orders',types,'labeled graphs',label_count,'terms',
          len(data['terms']),'largest coefficient',worst)

if __name__=='__main__':
    if not __debug__: raise SystemExit('run without -O')
    for path in sys.argv[1:]:check(path)
