"""Find the minimal unresolved spanning subgraphs of the two remaining catalogue hosts."""
import gzip
import json
import sys
from collections import Counter
from itertools import combinations


def edges(rows):
    return [(i,j) for i,j in combinations(range(len(rows)),2) if (rows[i]>>j)&1]


def folds_to_eleven(rows):
    for i,j in combinations(range(12),2):
        if rows[i]>>j&1:
            continue
        if all(not (rows[v]&rows[j]) for v in range(12) if rows[i]>>v&1):
            return True
    return False


def embeds(rows,target):
    candidates=[sum(1<<j for j,r in enumerate(target) if r.bit_count()>=s.bit_count())
                for s in rows]
    def search(unused,candidates):
        if not unused:
            return True
        u=min(unused,key=lambda i:candidates[i].bit_count())
        choices=candidates[u]
        rest=unused-{u}
        while choices:
            bit=choices & -choices
            choices^=bit
            v=bit.bit_length()-1
            restricted=candidates.copy()
            for j in rest:
                restricted[j]&=~bit
                if rows[u]>>j&1:
                    restricted[j]&=target[v]
            if search(rest,restricted):
                return True
        return False
    return search(set(range(12)),candidates)


def inspect(start,targets):
    seen=set()
    certified=set()
    remaining=Counter()
    minimal=[]
    def visit(rows):
        if rows in seen:
            return True
        if rows in certified:
            return False
        if folds_to_eleven(rows) or any(embeds(rows,t) for t in targets):
            certified.add(rows)
            return False
        seen.add(rows)
        pairs=edges(rows)
        remaining[len(pairs)]+=1
        bottom=True
        for i,j in pairs:
            child=list(rows)
            child[i]^=1<<j
            child[j]^=1<<i
            if visit(tuple(child)):
                bottom=False
        if bottom:
            minimal.append(rows)
        return True
    visit(tuple(start))
    return remaining,minimal,seen

def check_minor(rows,target,blocks):
    assert len(target)==len(blocks) and all(blocks)
    assert sum(block.bit_count() for block in blocks)==12
    assert all(not a&b for a,b in combinations(blocks,2))
    assert sum(blocks)==(1<<12)-1

    def neighbours(mask):
        result=0
        for v,neighbourhood in enumerate(rows):
            if mask>>v&1:
                result|=neighbourhood
        return result

    for block in blocks:
        connected=block & -block
        while True:
            expanded=connected|(neighbours(connected)&block)
            if expanded==connected:
                break
            connected=expanded
        assert connected==block
    for i,j in edges(target):
        assert neighbours(blocks[i])&blocks[j]


if __name__=='__main__':
    assert __debug__
    with gzip.open(sys.argv[1],'rt') as f:
        hosts=[g for g in json.load(f)['catalog'] if len(set(g))==12]
    targets=[hosts[i] for i in (0,1,2,5,6,7)]
    assert len(hosts)==8
    assert [i for i,g in enumerate(hosts) if min(r.bit_count() for r in g)>=4]==[5,6,7]
    assert [i for i,g in enumerate(hosts) if len(edges(g))>=25]==[7]
    assert tuple(hosts[7])==(3840,3712,3392,3264,2848,1232,556,298,149,83,47,31)
    unresolved=set()
    minimal=[]
    for k in (3,4):
        counts,leaves,seen=inspect(hosts[k],targets)
        assert counts==({24:1,23:7,22:15,21:9} if k==3 else {24:1,23:6,22:11,21:6})
        assert all(len(edges(g))==21 for g in leaves)
        unresolved.update(seen)
        minimal.extend(leaves)

    def representatives(graphs):
        groups={}
        for g in sorted(graphs):
            size=len(edges(g))
            group=groups.setdefault(size,[])
            if not any(embeds(g,h) for h in group):
                group.append(g)
        return groups

    bottoms=representatives(minimal)[21]
    assert len(bottoms)==4 and all(max(row.bit_count() for row in g)==5 for g in bottoms)
    clique_blocks=[(132,304,513,1098,2048),(74,304,513,1156,2048),
                   (148,258,513,1128,2048),(120,258,513,1156,2048)]
    bipartite_blocks=[(74,132,304,513,1024,2048),(74,132,304,513,1024,2048),
                      (104,148,258,513,1024,2048),(120,132,258,513,1024,2048)]
    for g,c,b in zip(bottoms,clique_blocks,bipartite_blocks):
        check_minor(g,[31^(1<<i) for i in range(5)],c)
        check_minor(g,[56]*3+[7]*3,b)
    all_types={n:len(group) for n,group in representatives(unresolved).items()}
    assert all_types=={21:4,22:8,23:5,24:2}
    print('Unresolved isomorphism classes by edge count:',dict(sorted(all_types.items())))
    print('Four minimal spanning obstructions:')
    print(*bottoms,sep='\n')
