"""Compare three-neighborhood certificate rows to a direct ordered-tuple count."""
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

from check_capped_flags import orbit_coefficients


def main():
    cap=F(31,50)
    vector=[5,-2,4,7,-3,1,-5,2]
    data=dict(n=7,lo='193/1000',hi='97/500',cap='61/250',cut_method='recursive',excess_tolerance='0',
              extraction='extract-97_500.json',three_color_extraction='threecore-97_500-31_50.json',
              terms=[[['local',3,1,7,str(cap)],2],[['union_psd',3,1,vector,7],5]])
    results,_,_=orbit_coefficients(data,Path(__file__))
    for graph,actual in results.items():
        def edge(u,v):
            a,b=sorted((u,v)); return (graph>>(b*(b-1)//2+a))&1
        raw=0
        for a,b,c,i,j,l in permutations(range(7),6):
            if not edge(a,b) or edge(a,c) or edge(b,c):continue
            def pattern(v):return edge(a,v)+2*edge(b,v)+4*edge(c,v)
            raw+=(31-50*(pattern(l)!=0))*(2*22500+5*vector[pattern(i)]*vector[pattern(j)])
        assert actual==F(raw,5040*7*50*22500)
    profile=[0,128,68,0,31,97,0,3]
    anchor=F(3,20)
    data['terms']=[[['mass_profile',3,1,list(enumerate(profile)),str(anchor)],1]]
    values,_,_=orbit_coefficients(data,Path(__file__))
    center=F(1,2)+anchor
    curvature=(F(data['hi'])-F(4,25))/(2*anchor)
    for graph,actual in values.items():
        def edge(u,v):
            a,b=sorted((u,v));return (graph>>(b*(b-1)//2+a))&1
        xy=twice_edges=linear=matched=0
        for a,b,c,i,j in permutations(range(7),5):
            if not edge(a,b) or edge(a,c) or edge(b,c):continue
            def weight(v):return profile[edge(a,v)+2*edge(b,v)+4*edge(c,v)]
            x,y=weight(i),weight(j)
            xy+=x*y; twice_edges+=edge(i,j)*x*y; linear+=x+y; matched+=1
        total=F(twice_edges,128**2)-F(4,25)*F(xy,128**2)
        total+=curvature*(F(xy,128**2)-center*F(linear,128)+center**2*matched)
        assert actual==total/2520
    print(len(results),'triple-neighborhood and variable-mass orbit comparisons')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
