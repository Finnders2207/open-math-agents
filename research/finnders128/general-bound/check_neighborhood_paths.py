"""Compare rooted path and complement rows against direct sampled vertex tuples."""
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

from check_capped_flags import orbit_coefficients
from neighborhood_paths import complement_line, overlap_parameters, path_upper


def check():
    hi, cap, union_cap = F(97,500), F(61,250), F(447,1000)
    bound = path_upper(hi,cap,union_cap)
    assert bound < F(15648,10**6)
    slope = F(1,20)
    base = complement_line(cap,slope)
    variance = (hi-2*hi**2-F(4,25)*(1-hi)**2-slope*(1-hi)-base)/F(54,25)
    assert variance < F(2452,10**6)
    v = [3,-5,8,0]
    terms = [[['path_bound',2,1,0,1],3], [['path_square',2,1,0,1,v],2],
             [['complement_line',2,1,1,[1,3],str(slope)],1]]
    data = dict(n=7,lo='193/1000',hi=str(hi),cap=str(cap),terms=terms,
                extraction='extract-97_500.json',bipartite_extraction='bipartite-97_500.json',
                cut_method='recursive',excess_tolerance='0')
    values,_,_ = orbit_coefficients(data,Path(__file__))
    for graph,actual in values.items():
        def edge(i,j):
            a,b = sorted((i,j))
            return (graph >> (b*(b-1)//2+a)) & 1
        matched = walks = prod = prod_walks = outside = outside_edges = outside_size = 0
        for x,y,i,j,k,l in permutations(range(7),6):
            if not edge(x,y):
                continue
            matched += 1
            flag_i = v[edge(x,i)+2*edge(y,i)]
            flag_j = v[edge(x,j)+2*edge(y,j)]
            walk = edge(x,k)*edge(k,l)*edge(l,y)
            walks += walk
            prod += flag_i*flag_j
            prod_walks += flag_i*flag_j*walk
            r1,r2 = 1-edge(x,i),1-edge(x,j)
            outside += r1*r2
            outside_edges += r1*r2*edge(i,j)
            outside_size += r1+r2
        total = 3*(bound*matched-walks)+F(2,22500)*(bound*prod-prod_walks)
        total += outside_edges-F(4,25)*outside-slope*outside_size/2-base*matched
        assert total/(5040*6) == actual
    # Nonadjacent roots permit a nonempty intersection. Test both choices of side.
    anchor = F(4,5)
    gain, curvature, error = overlap_parameters(cap, union_cap, anchor)
    data['terms'] = [[['overlap_bound',2,0,0,1,-1,str(anchor)],1],
                     [['overlap_square',2,0,0,1,1,str(anchor),v],2]]
    values,_,_ = orbit_coefficients(data,Path(__file__))
    for graph,actual in values.items():
        def edge(i,j):
            a,b = sorted((i,j))
            return (graph >> (b*(b-1)//2+a)) & 1
        moments = [[0]*4 for _ in range(2)]
        for x,y,i,j,k,l in permutations(range(7),6):
            if edge(x,y):
                continue
            xi,yi,xj,yj = edge(x,i),edge(y,i),edge(x,j),edge(y,j)
            outside = (1-max(xi,yi))*(1-max(xj,yj))
            twice_edges = edge(i,j)*(1-2*xi*yj)
            flags = v[edge(x,k)+2*edge(y,k)]*v[edge(x,l)+2*edge(y,l)]
            for row,sign,weight in zip(moments,(-1,1),(1,flags)):
                square = (xi-yi+sign*xi*yi)*(xj-yj+sign*xj*yj)
                for pos,value in enumerate((twice_edges,1,square,outside)):
                    row[pos] += weight*value
        def evaluate(row):
            edges,count,squared,outside = row
            return F(edges,2)+(error-F(2,25))*count-curvature*squared-gain*outside
        assert (evaluate(moments[0])+F(2,22500)*evaluate(moments[1]))/(3*5040) == actual
    print(len(values), 'exact rooted path and complement comparisons passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check()
