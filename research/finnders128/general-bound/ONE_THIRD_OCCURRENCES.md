# Two remaining systems of root neighbourhoods at minimum degree n/3

A subsequent counting argument reduces the second configuration to the first in every case. [Six roots suffice](SIX_ROOT_BOUNDARY.md)

A maximal triangle-free counterexample to the sparse-half conjecture with minimum degree n/3 must have at least one of the following two configurations.

1. There is an induced six-cycle. Each of its six vertices has degree n/3, and every vertex in the whole graph has exactly two neighbours on the cycle.
2. There is an indexed sequence of twelve vertices with occurrence graph number 2 in Meringer's catalogue of triangle-free 4-regular graphs of order twelve. Each root has degree n/3, and every vertex has exactly four neighbours counted with multiplicities in this sequence. The graph on the indices has adjacency masks given in row 2 of the supplied catalogue. The root-neighbourhoods permit just 25 types in this case.

The alternatives need not be disjoint. The separate twelve-root alternative is needed only for a graph requiring four colours. A four-chromatic six-root counterexample has four specified acyclic tripartite orientations. [Directed-cycle result](ORDERED_HEXAGON_HALVES.md) For a nonmaximal graph add edges on the same vertex set until it is maximal. A counterexample remains a counterexample, and the preceding dense-case result rules out a strict increase of the minimum degree above n/3. The root descriptions concern the maximal extension.

## Starting point in the literature

Łuczak, Polcyn and Reiher prove that a maximal triangle-free graph satisfying their property D₄ is a blow-up of an Andrásfai or Vega graph. Andrásfai graphs have sparse halves for all blow-up populations. The exact certificates in our dense-case proof cover every proper Vega blow-up already at minimum degree n/3. [Strong structure theorem, Theorem 1.2](https://arxiv.org/html/2406.10745v1) · [Sparse-half proof](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

Li and Li give the following reduction for a graph failing D₄. Some multiset of 3k roots, 1 ≤ k ≤ 4, meets every neighbourhood in at most k occurrences. Since each root has degree at least n/3, equality holds at every vertex, and every root has degree n/3. The graph H on the indices, with adjacency inherited from the original graph, is triangle-free and k-regular. Its degree sum 3k² is even. If k=2 then H is a six-cycle. It has no twins, so these roots are distinct. If k=4 then H is one of the twelve graphs in Meringer's catalogue. Indeed every component of a 4-regular triangle-free graph has at least eight vertices, by considering the disjoint neighbourhoods at the ends of an edge. Li and Li use this list to prove four-colourability at the boundary. Here it is the input to a further reduction for sparse halves. [Li and Li, Section 2.1](https://arxiv.org/html/2609.24097v1) · [Meringer's catalogue and adjacency lists](https://www.mathe2.uni-bayreuth.de/markus/REGGRAPHS/12_4_4.html)

## Removing impossible neighbourhoods

The type P of a vertex is its set of adjacent root indices. It is an independent four-set of H. Two vertices with intersecting types share a neighbour and cannot be adjacent. Each root of index i has type N_H(i). The normalized masses w_P are nonnegative, sum to one, and satisfy Σ_{P containing i} w_P = 1/3 for every i.

For i outside a realized type P, maximality gives a common neighbour of the vertex of type P and root i. If they are the same vertex any neighbour suffices. The new type Q must contain i and be disjoint from P. Repeatedly remove any P failing this test. If a root type is removed the host is impossible. There is also a forced-type rule. If P is realized, i is outside P, and P is disjoint from N_H(i), the common neighbour is disjoint from both four-sets. Its type must be their four-element complement. Apply this rule starting at the root types.

A six-root certificate consists of six incidence rows which sum to two in each realized type. For ordinary root rows this condition says exactly that every vertex sees two selected roots. More generally the verifier uses this test for six *distinct neighbourhood rows* of actual vertices. Their occurrence graph is triangle-free and 2-regular on six vertices, hence an induced six-cycle. Double counting their degrees gives n/3 at every selected root.

## The finite checks

| Catalogue hosts | Deduction |
|---|---|
| 3, 5, 7, 8, 10 | Some root type is pruned. |
| 1, 6, 9, 12 | Six original root rows already certify the six-cycle alternative. |
| 4 | Among the sixteen supports containing the forced types, eight reduce to a six-cycle and eight are impossible. |
| 11 | All 23 feasible supports have a sparse half. The largest certified cost is 23/1152, below 1/50. |
| 2 | The remaining twelve-root alternative. |

For host 4 the verifier first tests the original root rows. Where necessary it starts with the graph of disjoint selected types as an upper bound on possible edges. The degree in that upper graph, at a type j with positive mass, must be at least 1/3. If the largest possible degree at j is exactly 1/3, every vertex of that type must be adjacent to every vertex in every allowed neighbour type. Otherwise its degree would fall below n/3. All edges among those neighbours can therefore be erased from the upper graph. Repeat the checks with the new upper graph. Such a fully determined neighbourhood supplies an additional available row for the six-root test.

For host 11, the type graph is triangle-free. Only eight types are optional after retaining the original root types. The verifier examines all 256 supports and intersects their incidence constraints with the minimum-degree constraints in the upper graph. In 233 cases at least one asserted positive mass cannot be positive, or the polytope is empty. For the other 23 it checks the sparse-half inequality on the entire polytope by convex interpolation. A half in the upper graph also works for the original graph.

For completeness, the polytope calculation starts with the simplex of masses. Intersect successively with each incidence hyperplane. Keep the vertices on it and the intersections with the edges crossing it. Two vertices form an edge if their minimal common face has no third vertex. In the original slices the only inequalities are nonnegativity, so this is tested by containment of supports in the union of the two endpoint supports. Later degree cuts also use the newly tight inequalities. Restricting to fewer allowed types selects a face of the original polytope. The finite half certificates use the same edge-bisection, interpolation and integer rounding as the earlier Vega proof. The 94 leaf checks use rational arithmetic. [Interpolation argument](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

Run `python3 check_one_third_occurrences.py` in the accompanying directory with assertions enabled. The catalogue numbering is that of the linked adjacency file. Independently generating all such graphs with nauty geng and comparing their canonical graph6 encodings reproduced the same twelve entries.
