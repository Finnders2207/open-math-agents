"""Check the two-root identity directly from cut counts on small finite graphs."""
from itertools import combinations, product
from fractions import Fraction as F


def audit(n, edges):
    parts = []
    best = len(edges)
    # Keep vertex zero on one designated side to avoid complementary duplicates.
    for mask in range(1, 1 << n, 2):
        internal = sum(((mask >> u) ^ (mask >> v)) & 1 == 0 for u,v in edges)
        if internal < best:
            best = internal
            parts = []
        if internal == best and mask < (1 << n) - 1:
            parts.append(mask)
    eset = {frozenset(e) for e in edges}
    for mask in parts:
        X = [i for i in range(n) if mask >> i & 1]
        Y = [i for i in range(n) if not mask >> i & 1]
        if len(X) > len(Y):
            X,Y = Y,X
        ex = [(i,j) for i,j in combinations(X,2) if frozenset((i,j)) in eset]
        ey = [(i,j) for i,j in combinations(Y,2) if frozenset((i,j)) in eset]
        cross = [(i,j) for i,j in product(X,Y) if frozenset((i,j)) in eset]
        sign = {(i,j): 2 * int((i,j) in cross) - 1 for i,j in product(X,Y)}
        kernels = []
        actual = 0
        signed = 0
        for v,z in product(X,Y):
            polar = {**{i:sign[i,z] for i in X}, **{i:sign[v,i] for i in Y}}
            candidates = []
            for orientation in (1,-1):
                color = {**polar, **{i:orientation*polar[i] for i in Y}}
                candidates.append(sum(color[i] == color[j] for i,j in edges))
            assert min(candidates) >= best
            actual += min(candidates)
            kernel = sum(sign[i,z]*sign[v,j] for i,j in cross)
            signed += sign[v,z]*kernel
            kernels.append(abs(kernel))
        roots = len(X)*len(Y)
        # Counts in edge units summed over all root pairs.
        savings_x = len(X)*sum(sign[i,z] != sign[j,z] for i,j in ex for z in Y)
        savings_y = len(Y)*sum(sign[v,i] != sign[v,j] for i,j in ey for v in X)
        assert 2*(actual-best*roots+savings_x+savings_y) == len(cross)*roots-sum(kernels)
        gram = {(i,j):sum(sign[v,i]*sign[v,j] for v in X) for i,j in product(Y,Y)}
        field = {j:sum(sign[v,j] for v in X) for j in Y}
        assert 2*signed == sum(f*f+f*field[j] for (i,j),f in gram.items())
    return len(parts)


if __name__ == '__main__':
    assert __debug__
    all_edges = list(combinations(range(5),2))
    graphs = cuts = 0
    for bits in range(1 << len(all_edges)):
        edges = [e for i,e in enumerate(all_edges) if bits >> i & 1]
        if not any(all(pair in edges for pair in combinations(triple,2)) for triple in combinations(range(5),3)):
            graphs += 1
            cuts += audit(5,edges)
    petersen = [(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)]
    petersen += [(5+i,5+(i+2)%5) for i in range(5)]
    cuts += audit(10,petersen)
    print(graphs, 'labeled five-vertex triangle-free graphs and the Petersen graph;', cuts, 'maximum cuts')
