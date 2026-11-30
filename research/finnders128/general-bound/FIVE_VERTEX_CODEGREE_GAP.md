# A five-vertex condition for sparse halves, at every density

There is an absolute ε>0 with the following property. In a triangle-free graph G choose x,y,z independently and uniformly, and write c(x,y)=|N(x)∩N(y)|/n. Set

    R(G) = (1/2) E[1_{yz edge, xy and xz nonedges} (c(x,y)−c(x,z))²].

If R(G)≤ε, then floor(n/2) vertices span at most n²/50 edges. Degrees, component sizes and the connectivity of individual antineighbourhoods are unrestricted. The constant is existential.

There is also a stability statement. If R→0 and the normalized minimum fractional half cost β is at least 1/50−o(1), the graph is o(n²) edits from a balanced pentagon or Petersen blow-up. Thus if the normalized average degree tends to 3/10, only the Petersen alternative remains.

## The statistic counts motifs on at most five vertices

Write C₄, C₅ and K for labelled homomorphism densities of the four-cycle, five-cycle and K₂,₃. With d(y)=|N(y)|/n one has

    R = E[d(y)c(x,y)²] − C₅ − K.

Expand the square first with only yz required. The two squared terms total 2 E[d(y)c(x,y)²]. The mixed term is minus twice C₅, by integrating the two common neighbours. Removing triples with xy an edge removes exactly K: then c(x,y)=0 and summing y on edges xy,yz gives the third power of c(x,z) on integration. The other exclusion removes another K and the exclusions never overlap by triangle-freeness. The identity holds also with coincident sampled positions. The first term counts a four-cycle with a pendant edge at one vertex. Thus at every degree the test uses just three five-vertex homomorphism densities: the four-cycle with a leaf, the five-cycle and K₂,₃. Their difference is cut-continuous. For a regular graph of normalized degree d the test becomes simply **dC₄−C₅−K≤ε**. [Finite identity check](check_five_vertex_codegree.py)

The earlier two-neighbourhood estimate gives 8β≤d−2C₄/d−2R/d² on a regular triangle-free graph of positive degree. Consequently all regular counterexamples, at every degree, must improve on the bound d/8−C₄/(4d) by at least ε/(4d²). In particular some absolute η>0 suffices in the following moment criterion: if C₄≥d(d−4/25)/2−η, the graph has a sparse half. Indeed a counterexample would instead have C₄<d(d−4/25)/2−ε/d; d≤1 suffices to take η=ε. [Two-neighbourhood estimate](RESIDUAL_CODEGREES.md)

## A finite edge-colouring observation

Let F be a finite connected triangle-free graph. Give each nonedge a real number. Suppose that in every triple spanning just one edge the two nonedges receive the same number. Then **all nonedges between vertices with different neighbourhoods have the same number**.

To prove this, take any real threshold. Colour the edges of F green and the nonedges of its complete graph red or blue according to their position relative to the threshold. No triangle uses all three colours, by the hypothesis on one-edge triples. Gallai's partition theorem gives a partition into at least two nonempty blocks, with every interblock rectangle monochromatic and at most two colours appearing across the partition. Every block has a green edge to its exterior by connectedness, and is therefore independent in F: a green edge inside the block would form a triangle with an outside green neighbour. Its vertices have identical neighbourhoods by the interblock rule. Thus nonedges with different endpoint neighbourhoods run between blocks. Green already occurs between blocks, so all these nonedges have the same threshold colour. Any two distinct real values could be separated by a threshold, proving the assertion. Orders one and two are immediate. [Gallai's partition theorem in the edge-colouring formulation](https://www.renyi.hu/~simonyi/galcol.pdf)

## From the edge condition to a common codegree

Consider a triangle-free graphon W with R(W)=0. Here c(x,y)=∫W(x,u)W(y,u)du, and the three incidence tests in R use W(y,z)(1−W(x,y))(1−W(x,z)). Decompose the graphon into its countably many positive-mass connected components and any remaining zero part. R decomposes as Σ aᵢ⁵ R(Wᵢ), with component masses aᵢ and internal probability normalized to one. Indeed a contributing edge yz lies in a single component, and a root x outside it has both codegrees zero. It is enough to classify one connected component at a time. [Janson, connectedness and component decomposition](https://arxiv.org/abs/0802.3795)

In a connected component sample a countably infinite random graph in the usual way, with independent latent positions and independent edges conditional on them. It is connected almost surely by Janson's connectedness theorem. Label each sampled nonedge by the **population** codegree of its latent positions. Almost surely every triple spanning just one sampled edge has equal labels on its nonedges, by R=0 and countability. For a pair at positions x,y put l=d(x)+d(y)−2c(x,y). This is precisely the probability that a fresh sampled vertex distinguishes the pair by being adjacent to just one endpoint. Every sampled pair with l>0 is therefore distinguished almost surely somewhere in the countably infinite sample.

Take two sampled nonedges of that kind. Choose witnesses distinguishing their endpoints and connect all these vertices by finitely many paths in the sampled graph. The induced subgraph on the resulting finite vertex set is connected and satisfies the observation above. The witnesses ensure each marked pair still has different neighbourhoods there. Hence the two population codegrees are equal.

This forces a single common codegree μ for almost every pair with weight (1−W(x,y))l(x,y)>0 in the component. Indeed otherwise two disjoint independently sampled pairs would have positive probability of being nonedges with l>0 and population codegrees on opposite sides of some rational threshold. If the comparison measure is zero, there is no condition to enforce. In either case the statistic D in the [codegree classification](CODEGREE_STABILITY.md) vanishes in the component. That proof identifies the possibilities as complete bipartite components or uniform blow-ups of finite triangle-free strongly regular graphs. This step allows fractional limiting kernels and equal-neighbourhood exceptions.

Conversely a disjoint union of complete bipartite components, uniform blow-ups of triangle-free strongly regular graphs and isolated vertices has R=0. Within a strongly regular component, a root twin cannot be an endpoint of an edge entirely in the antineighbourhood of that root. Both endpoints of each such edge thus have the same codegree with the root. In a complete bipartite component the rooted residual edges are absent. A root in another component has codegree zero with each endpoint. This gives an exact description of the zero set, also for finite weighted graphs.

## The exact half inequality

Each classified component has a fractional half costing at most 1/50 in its own normalization, with strict inequality except at the uniform pentagon and Petersen blow-ups. These are the strict bounds from Razborov's strongly regular calculation detailed in the classification. Select a half in each component and in the zero part. In the overall normalization this costs at most Σ aᵢ²/50, which is strictly less than 1/50 unless one component has full mass. Consequently the only kernels with R=0 and β≥1/50 are the two balanced extremizers.

For a sequence with R→0 and β≥1/50−o(1), take a cut-convergent subsequence. The limit is triangle-free and satisfies these last two limiting conditions by motif continuity and cut-continuity of fractional half cost. Cut convergence to either zero-one finite template gives edit convergence to its balanced blow-up, as shown in the classification. Norin and Yepremyan's theorems in a neighbourhood of the pentagon or Petersen graph then supply a floor-sized sparse half in the finite graphs. Any violation of that integer conclusion also violates the fractional bound by pairwise rounding, so a counterexample sequence with R→0 is impossible. This proves the uniform ε assertion. Bounded orders can equivalently be handled by balanced blow-up. [Strict cases and edit convergence](CODEGREE_STABILITY.md) · [Finite stability theorems](https://arxiv.org/abs/1311.5818)

## Which pentagons a counterexample must contain

In a maximal triangle-free finite graph each distinct nonadjacent pair has at least one common neighbour. For a vertex x and an ordered edge yz with neither endpoint adjacent to x, choose one common neighbour of x,y and one of x,z. They are distinct by triangle-freeness and yield a pentagon x,p,y,z,q. Its two diagonals from x have codegrees c(x,y),c(x,z). Conversely, these are exactly the two codegrees tested at x and the opposite edge of any pentagon.

Thus in a maximal triangle-free graph, **all five diagonal codegrees are equal on every individual pentagon if and only if R=0**: equality of the two diagonals at each of its five vertices propagates around the pentagram. The common value may initially be allowed to depend on the pentagon. By the classification this condition already forces a complete bipartite graph or a balanced blow-up of a triangle-free strongly regular graph, for connected graphs of order at least two.

More quantitatively, there is a universal κ>0 such that every maximal triangle-free counterexample has at least κn⁴ distinct pentagons on each of which two diagonals from the same vertex differ in common-neighbour count by at least κn. Indeed take ε from the theorem, decreasing it below 1/4 if necessary. R>ε implies that at least εn³ ordered triples meet the incidence tests and have a normalized codegree difference exceeding √ε, since the integrand is at most one and its mean exceeds 2ε. For each such triple the larger diagonal has at least √ε n common neighbours and the smaller has at least one. The resulting labelled walks are distinct and each unoriented cycle has ten labellings. One may take κ=ε^(3/2)/10. If every distinct nonedge already has at least γn common neighbours, the same reasoning gives at least γκn⁵ such cycles. Any counterexample remains a counterexample upon saturation on its vertex set, so this applies to every maximal extension.
