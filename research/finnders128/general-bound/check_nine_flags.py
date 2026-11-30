"""Exact nine-position replay for rooted sparse-half inequalities."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import json
import sys

from check_capped_flags import orbit_coefficients
from check_independent_extraction import check_certificate
from recursive_partition_rows import cut_line


def pair_position(i, j):
    a, b = sorted((i, j))
    return b*(b-1)//2 + a


def induced(graph, order):
    return sum(((graph[v] >> u) & 1) << (j*(j-1)//2+i)
               for j,v in enumerate(order) for i,u in enumerate(order[:j]))


def adjacency(mask, n):
    return tuple(sum(1 << j for j in range(n) if i != j and
                     (mask >> pair_position(i,j)) & 1) for i in range(n))


def canonical(graph):
    """Canonical code and automorphism count, by refinement and individualization."""
    def visit(parts):
        while True:
            masks = [sum(1 << v for v in part) for part in parts]
            refined = []
            for part in parts:
                groups = defaultdict(list)
                for v in part:
                    groups[tuple((graph[v] & m).bit_count() for m in masks)].append(v)
                refined.extend(groups[key] for key in sorted(groups))
            if len(refined) == len(parts):
                break
            parts = refined
        ways = 1
        for index, part in enumerate(parts):
            twins = defaultdict(list)
            for v in part:
                twins[graph[v]].append(v)
            if len(twins) == 1:
                ways *= factorial(len(part))
                continue
            best = None
            count = 0
            for group in twins.values():
                chosen = group[0]
                split = [[chosen], [v for v in part if v != chosen]]
                code, num = visit(parts[:index] + split + parts[index+1:])
                if best is None or code < best:
                    best, count = code, 0
                if code == best:
                    count += num*len(group)
            return best, count
        return induced(graph, sum(parts, [])), ways
    return visit([list(range(len(graph)))])


def nine_types():
    graphs = [(0,)]
    for n in range(2, 10):
        reps = {}
        for graph in graphs:
            for neighbors in range(1 << (n-1)):
                if any((neighbors >> i) & 1 and row & neighbors
                       for i, row in enumerate(graph)):
                    continue
                child = tuple(row | (((neighbors >> i) & 1) << (n-1))
                              for i,row in enumerate(graph)) + (neighbors,)
                key, _ = canonical(child)
                reps[key] = child
        graphs = list(reps.values())
    assert len(graphs) == 1897
    assert sum(factorial(9)//canonical(g)[1] for g in graphs) == 246348115
    return graphs


def root_tables(types):
    """Map the induced labeled root to a reference labeling and its symmetries."""
    lookup = {}
    automorphisms = defaultdict(list)
    for k, typ in types:
        graph = adjacency(typ,k)
        for order in permutations(range(k)):
            # Source position j corresponds to reference vertex order[j].
            mask = induced(graph,order)
            key = (k,mask)
            if key in lookup:
                assert lookup[key][0] == typ
            else:
                lookup[key] = (typ,order)
            if mask == typ:
                automorphisms[k,typ].append(order)
    return lookup,automorphisms


@lru_cache(None)
def transform(pattern, order):
    return sum(((pattern >> i) & 1) << v for i,v in enumerate(order))


def rooted_contributions(terms, lo, hi):
    rules = defaultdict(list)
    for spec,weight in terms:
        kind,k,t,*args = spec
        assert k in (5,7) and 0 <= t < 1 << (k*(k-1)//2)
        if kind == 'nsquare':
            values = dict(args[0])
            assert all(type(v) is int for v in values.values())
            rules[k,t].append((kind,weight,values))
        elif kind == 'nprofile':
            assert k == 7
            values = dict(args[0])
            assert all(type(v) is int and 0 <= v <= 128 for v in values.values())
            anchor = F(args[1]) if args[1] is not None else None
            assert anchor is None or anchor > 0
            intercept,slope = cut_line(hi,anchor)
            rules[k,t].append((kind,weight,values,intercept,slope))
        else:
            assert k == 7 and kind in ('nhi','nlo') and not args
            rules[k,t].append((kind,weight))
    roots,autos = root_tables(rules)

    @lru_cache(None)
    def label(k,t,p,q=-1,e=0):
        if q < 0:
            return min(transform(p,order) for order in autos[k,t])
        best = None
        for order in autos[k,t]:
            a,b = sorted((transform(p,order),transform(q,order)))
            score = 2*((b << k) + a) + e
            if best is None or score < best:
                best = score
        return best

    @lru_cache(None)
    def value(k,t,p,q,e):
        score = 0
        for kind,w,*args in rules[k,t]:
            if kind == 'nsquare':
                v, = args
                score += F(w*v.get(p,0)*v.get(q,0),22500)
            elif kind == 'nhi':
                score += w*(hi-e)
            elif kind == 'nlo':
                score += w*(e-lo)
            else:
                values,intercept,slope = args
                x,y = F(values.get(p,0),128), F(values.get(q,0),128)
                score += w*(e*x*y - hi*(x+y-1)/2 - intercept/2
                            - slope*(2*x-1)*(2*y-1)/8)
        return score

    def evaluate(graph):
        result = 0
        for k in {k for k,t in rules}:
            score = 0
            for sub in combinations(range(9),k):
                code = induced(graph,sub)
                if (k,code) not in roots:
                    continue
                t,order = roots[k,code]
                extra = [i for i in range(9) if i not in sub]
                patterns = [transform(sum(((graph[v] >> u)&1) << i for i,u in enumerate(sub)),
                                      order) for v in extra]
                def joined(i,j):
                    return (graph[extra[i]] >> extra[j]) & 1
                if k == 7:
                    p,q = sorted(label(k,t,s) for s in patterns)
                    score += value(k,t,p,q,joined(0,1))
                else:
                    for i in (1,2,3):
                        j,l = [v for v in (1,2,3) if v != i]
                        p = label(k,t,patterns[0],patterns[i],joined(0,i))
                        q = label(k,t,patterns[j],patterns[l],joined(j,l))
                        score += value(k,t,min(p,q),max(p,q),0)
            result += F(score, 36 if k == 7 else 378)
        return result
    return evaluate


def verify(filename):
    path = Path(filename)
    data = json.loads(path.read_text())
    lo,hi,cap = (F(data[key]) for key in ('lo','hi','cap'))
    assert data['n'] == 9 and F(4,25) <= lo <= hi <= cap <= F(1,2)
    proof = data.get('extraction', 'extract-'+str(hi).replace('/','_')+'.json')
    upper, independent, _ = check_certificate(path.with_name(proof))
    assert hi <= upper and cap >= independent
    lifted, direct = [], []
    for spec,w in data['terms']:
        assert type(w) is int and w > 0
        if spec[0] == 'lift':
            lifted.append((spec[1],w))
        else:
            direct.append((spec,w))
    mass = sum(w for _,w in lifted)
    norm = mass + sum(w for _,w in direct)
    assert norm > 0
    by_child = {}
    if lifted:
        subdata = dict(n=8,lo=str(lo),hi=str(hi),cap=str(cap),terms=lifted,
                       extraction=proof,cut_method='recursive',excess_tolerance='0')
        for prerequisite in ('bipartite_extraction','three_color_extraction'):
            if prerequisite in data:
                subdata[prerequisite] = data[prerequisite]
        values,_,_ = orbit_coefficients(subdata,path)
        by_child = {canonical(adjacency(m,8))[0]:mass*v for m,v in values.items()}
        assert len(by_child) == 410

    @lru_cache(None)
    def child_value(mask):
        return by_child[canonical(adjacency(mask,8))[0]]

    direct_value = rooted_contributions(direct,lo,hi)
    worst = None
    for graph in nine_types():
        total = direct_value(graph)
        if lifted:
            total += sum(child_value(induced(graph,s))
                         for s in combinations(range(9),8))/9
        assert total < 0, (graph,total)
        if worst is None or total > worst:
            worst = total
    print(path.name,lo,hi,'1897 types, 246348115 labelings, largest coefficient',worst/norm)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for arg in sys.argv[1:]:
        verify(arg)
