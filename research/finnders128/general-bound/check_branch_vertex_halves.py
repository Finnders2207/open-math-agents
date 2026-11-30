"""Exact branch-vertex extension test for arbitrary triangle-free weighted hosts."""
from itertools import combinations, permutations

def andrasfai(k):
    n=3*k-1
    return tuple(sum(1<<j for j in range(n) if k<=(j-i)%n<=2*k-1) for i in range(n))

def embedding(rows,target,transitive=False):
    n,m=len(rows),len(target)
    if n>m:return None
    domains=[sum(1<<j for j,row in enumerate(target)
                 if u.bit_count()<=row.bit_count() and n-u.bit_count()<=m-row.bit_count()) for u in rows]
    if transitive:
        root=max(range(n),key=lambda i:rows[i].bit_count())
        domains[root]&=1
    def visit(left,dom,assignment):
        if not left:return tuple(assignment)
        i=min(left,key=lambda i:dom[i].bit_count())
        rest=left-{i}
        available=dom[i]
        while available:
            bit=available&-available
            available^=bit
            j=bit.bit_length()-1
            new=dom.copy()
            for k in rest:
                new[k]&=(target[j] if rows[i]>>k&1 else ~(target[j]|bit))
            if all(new[k] for k in rest):
                assignment[i]=j
                answer=visit(rest,new,assignment)
                if answer:return answer
        return None
    return visit(set(range(n)),domains,[-1]*n)

def edge_pairs(graph):
    return {pair for pair in combinations(range(len(graph)),2) if graph[pair[0]]>>pair[1]&1}

def escape_sets(graph,bad):
    old=edge_pairs(graph)
    choices=[(u,v) for u,v in combinations(range(len(graph)),2)
             if (u,v) not in old and not graph[u]&graph[v]]
    escapes=[]
    for size in (1,2):
        for extra in combinations(choices,size):
            h=list(graph)
            for u,v in extra:
                h[u]|=1<<v
                h[v]|=1<<u
            if tuple(h) in bad or any(h[u]&h[v] for u,v in extra):continue
            escapes.append(frozenset(extra))
    return escapes

def images(graph):
    n=len(graph)
    E=edge_pairs(graph)
    for p in permutations(range(n)):
        g=[0]*n
        for u,v in E:
            a,b=p[u],p[v];g[a]|=1<<b;g[b]|=1<<a
        yield tuple(g)

def blocked(graph,escapes,budget=11):
    old=edge_pairs(graph)
    def search(picked,left):
        needed=old|picked
        if len(needed)>budget:return None
        degrees=[sum(i in e for e in needed) for i in range(7)]
        if max(degrees)>4 or sum(d>3 for d in degrees)>1:return None
        if not left:return picked
        choose=min(left,key=len)
        for e in sorted(choose):
            hit=search(picked|{e},[s for s in left if e not in s])
            if hit is not None:return hit
        return None
    return search(set(),escapes)


def extend_catalogue(previous):
    by_degrees={}
    for g in previous:
        n=len(g)
        for neighbours in range(1<<n):
            if any(row & neighbours for i,row in enumerate(g) if neighbours>>i&1):
                continue
            candidate=tuple(row | (((neighbours>>i)&1)<<n) for i,row in enumerate(g))+(neighbours,)
            sig=tuple(sorted(r.bit_count() for r in candidate))
            bucket=by_degrees.setdefault(sig,[])
            if not any(embedding(candidate,h) for h in bucket):
                bucket.append(candidate)
    return [g for bucket in by_degrees.values() for g in bucket]

def main():
    h0=(1600,1312,1168,2944,2820,2690,2433,108,90,57,2055,1144)
    h1=(1792,3264,3232,3152,680,340,554,278,2209,2129,15,782)
    targets=[(andrasfai(7),True),(h0,False),(h1,False)]
    for h,_ in targets:
        assert all(not row & h[j] for row in h for j in range(len(h)) if row>>j&1)
        for u,v in combinations(range(len(h)),2):
            assert h[u]>>v&1 or h[u]&h[v]
            assert any(h[j]&h[v] for j in range(len(h)) if h[u]>>j&1)
    catalog=[()]
    for n in range(1,8):
        catalog=extend_catalogue(catalog)
        if n not in (6,7):continue
        bad=[g for g in catalog if not any(embedding(g,h,transitive) for h,transitive in targets)]
        assert (len(catalog),len(bad))==((38,0) if n==6 else (107,10))
    labelled_bad={copy for g in bad for copy in images(g)}
    for g in bad:
        escape=escape_sets(g,labelled_bad)
        assert blocked(g,escape) is None
    print('PASS: 38 six-vertex graphs, 107 seven-vertex graphs, all ten partial completions certified')

if __name__=='__main__':
    assert __debug__
    main()
