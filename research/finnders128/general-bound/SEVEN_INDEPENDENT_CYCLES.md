# Sparse halves for hosts with at most seven independent cycles per component

Let G admit a homomorphism to a triangle-free graph H. Suppose that every connected component of H can be made a tree by deleting at most seven edges. Then G has a set of floor(n/2) vertices spanning at most n²/50 edges. In particular H may have arbitrarily many vertices and its vertex classes in G may have arbitrary populations. The coefficient is sharp on balanced pentagon blow-ups.

The cycle rank of a connected graph is r=|E|−|V|+1. Prune leaves and consider one nonempty 2-core, as in the [branching-vertex proof](BRANCH_VERTEX_HALVES.md). With b vertices of degree at least three, the identity Σ(deg−2)=2r−2 gives b≤12. For b≤6 apply the six-branch result. If b=12 then r=7 and every branching vertex has degree three. The full core is subcubic, covered by the [subcubic-host theorem](../erdos128_subcubic.zip). It remains to treat 7≤b≤11.

Split the core into chains between branching vertices. There are r+b−1 chains, counting repeated endpoint pairs and returning chains with their multiplicities. In any of the seven targets used below, adjacent labels support walks of length one, equal or nonadjacent labels support walks of length two, distinct labels support walks of length three, and all pairs support walks of every greater length. These assertions follow from the pairwise neighbourhood tests and the length-four argument in the branching-vertex proof. A chain returning to its starting vertex has length at least four. Thus only three kinds of constraints matter on distinct branching vertices. A one-edge chain requires adjacency, a two-edge chain forbids adjacency, and a three-edge chain forbids equality. The first two conditions cannot coexist on a pair in a triangle-free graph.

## The finite adjacency test

Start with the simple graph X of pairs supporting a one- or two-edge chain. Its degree at each vertex is at most the degree in the core. Consequently

    Σ_v max(0,deg_X(v)−3) ≤ 12−b.

Add pairs in any order as long as the displayed bound survives, until X is maximal for this bound. Declare each added pair a forbidden adjacency. Its positive pairs, from one-edge chains, still form a triangle-free graph F. An injection of the b branching vertices that respects every prescribed adjacency and nonadjacency is sufficient, since distinctness covers every three-edge chain.

Enumerate the maximal X up to isomorphism. Its maximum degree is at most 15−b. The vertices of degree below three form a clique by maximality, and have total degree deficit below three at most four. There can be at most three such vertices. A clique of three gives deficit three, a clique of two gives deficit at most four, and one vertex gives deficit at most three. Therefore the edge count lies between ceil((3b−4)/2) and b+6. These restrictions only accelerate generation. Each generated graph is also checked for maximality against every missing pair.

For each X and every triangle-free subset of its pairs prescribed positive, seek an injection into one of six certified maximal twelve-vertex graphs at catalogue indices 7, 0, 1, 2, 5, 6, or into the Andrásfai graph A₉. The code tries each candidate label, intersecting the remaining domains with its neighbours or nonneighbours according to the incident prescriptions. The walk tests are checked directly on the target rows. [Twelve-vertex proofs](TWELVE_HOST_OBSTRUCTIONS.md) · [Andrásfai sparse halves](https://arxiv.org/abs/1609.05712)

| Branch vertices | Maximal constraint graphs | Triangle-free sign assignments | Assignments requiring identification |
|---:|---:|---:|---:|
| 7 | 53 | 167,274 | 0 |
| 8 | 318 | 2,184,243 | 12 |
| 9 | 876 | 12,651,363 | 0 |
| 10 | 1,323 | 39,725,312 | 4 |
| 11 | 940 | 57,245,098 | 0 |

## Why all sixteen exceptions extend

Fix the positive pairs of an exceptional assignment. Enumerate each subset N of its negative pairs as the pairs with an actual two-edge chain. This step accounts for pairs added only when making X maximal. If an injection works on these genuine constraints, it suffices. Otherwise test identifications one pair at a time, asking for a map injective on the remaining labels. Keep every pair for which this gives a valid map respecting the positive pairs and N.

If none of these maps extended over the actual graph, every retained pair would have to support a three-edge chain. Only equality at that pair can obstruct the extension. Count one chain for each positive pair, one for each pair in N, and one extra for every retained pair, counting multiplicity if these classes overlap. Let d_v count their incidences. The actual branch degrees are at least max(3,d_v). Thus their sum would be at most 2(r+b−1)≤2(b+6). The checker finds that the forced incidences give a sum of the lower bounds strictly exceeding 2(b+6) in every remaining case. At least one map therefore extends. All claims follow for real weights by composing homomorphisms and for ordinary vertex halves by rounding.

The [portable checker](../erdos128_seven_cycle_rank.zip) regenerates the maximal constraint graphs with nauty, enumerates all sign assignments, and independently searches the possible identifications for every assignment left by the injective test. Extract it, then run Python 3.10 or newer with assertions enabled and a C++17 compiler available, passing the path to nauty's geng executable. [nauty and Traces](https://pallini.di.uniroma1.it/)

    python3 check_cycle_rank_seven.py /path/to/geng
