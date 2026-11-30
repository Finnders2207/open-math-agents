"""Locate a single twelve-label four-chromatic obstruction inside the Clebsch cases."""
from itertools import combinations, permutations
from check_regular_p6 import CLEBSCH, VERTICES, induced, orbits, three_colourable

def images(mask):
    result=set()
    index={v:i for i,v in enumerate(VERTICES)}
    support=[v for i,v in enumerate(VERTICES) if mask>>i&1]
    for perm in permutations(range(5)):
        permuted=[sum(((v>>i)&1)<<perm[i] for i in range(5)) for v in support]
        for shift in VERTICES:
            result.add(sum(1<<index[v^shift] for v in permuted))
    return result

def main():
    small=0x3ded
    extended=0x3def
    g=induced(CLEBSCH,small)
    v=[3,6,5,9,8]
    u=[4,7,2,0,1]
    apex=10
    edges={tuple(sorted((i,j))) for i,row in enumerate(g) for j in range(i) if row>>j&1}
    expected={(v[i],v[(i+1)%5]) for i in range(5)}
    expected.update((u[i],v[(i+t)%5]) for i in range(5) for t in (-1,1))
    expected.update((apex,j) for j in u)
    assert edges=={tuple(sorted(pair)) for pair in expected}
    labels=[i for i in range(16) if small>>i&1]
    assert extended==small|2 and not small&2
    assert {j for j,x in enumerate(labels) if CLEBSCH[1]>>x&1}=={u[0],u[1],v[3]}
    copies=images(extended)
    assert len(copies)==480
    found={}
    for mask,count in orbits():
        rows=induced(CLEBSCH,mask)
        if three_colourable(rows) or any(i!=j and not a&~b for i,a in enumerate(rows) for j,b in enumerate(rows)):
            continue
        found[mask]=sum(not h&~mask for h in copies)
    assert found=={0x3ded:0,0x3def:1,0x3dff:4,0x3ffd:6,0x3fff:18,0x7eff:36,0x7fff:120,0xffff:480}
    print('PASS: eight four-chromatic reduced supports;',found)

if __name__=='__main__':
    assert __debug__
    main()
