# Exactly n/3 neighbours at the minimum

Let G be triangle-free and have minimum degree n/3. Write T for the vertices of degree exactly n/3. If G has no sparse half, there must be a probability distribution p supported on T such that, for every vertex v of G,

    Σ_{t adjacent to v} pₜ = 1/3.

Consequently G has fractional chromatic number at most three, and the subgraph induced by the positive support of p has minimum degree at least two and at least six vertices. In particular the dense-case theorem extends to equality whenever G[T] is a forest, |T| ≤ 5, or the fractional chromatic number exceeds three.

## Changing the population

Consider the finite matrix whose rows are indexed by T, columns by all vertices, and entries are adjacency indicators. If some probability vector q on the columns gives every row mass strictly greater than 1/3, mix a small positive proportion of q with the uniform vertex population. This strictly increases every formerly tight neighbourhood above 1/3. All other neighbourhoods retain their strict inequality for sufficiently small mixing proportions. Positive rational populations with this property can approach uniform as closely as desired, since the inequalities are strict.

A rational population can be realized as a finite independent blow-up, with multiplicities chosen to give even order. Its minimum degree exceeds a third of its order. Apply the dense-case theorem and divide the selected multiplicities by this order. Along a convergent subsequence the selected fibre vectors converge to a feasible half at the original uniform population. The edge cost is a continuous quadratic function and remains at most 1/50. Pairwise rounding gives the desired floor-sized vertex set in G. [Dense-case theorem and certificates](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

In the remaining case, finite minimax gives a probability distribution p on T such that each column has p-weighted neighbourhood mass at most 1/3. The mean of these masses over all vertices of G is exactly 1/3: every row used by p has ordinary degree n/3. Hence every column has mass exactly 1/3. This proves the asserted alternative.

## Restrictions on the obstruction

Each neighbourhood N(t) is an independent set. Giving it fractional colouring weight 3pₜ covers every vertex with total weight one and uses total weight three. This gives the fractional chromatic bound.

Scale p by three, so the support has total mass three and every vertex sees mass one. Let H be its induced graph. Isolated vertices are impossible. Suppose a vertex in H has a unique neighbour u. Then u has mass one. Every neighbour of u already sees all its required mass at u and has no other neighbour in H. This entire component is a star whose leaves have combined mass one because they are precisely the neighbours of u. The component uses total mass two. The remaining mass one cannot support a further component: each vertex in it would have to see mass one and has positive mass itself. Thus H has minimum degree at least two.

A triangle-free graph on at most five vertices with minimum degree at least two is connected and is a four-cycle, a five-cycle or a complete bipartite graph with parts of sizes two and three. Indeed each component has order at least four. A nonbipartite graph this small must be a chordless five-cycle. In a bipartite graph both parts have at least two vertices, and each vertex facing a part of size two must see that whole part. Complete bipartite components with all neighbourhood masses one have total mass two. On a five-cycle summing all five neighbourhood equations gives twice the total mass equal to five. Neither possibility has mass three.

More generally, if H has maximum degree at most two, then it is a union of cycles. Summing the neighbourhood equations over H gives |V(H)| = 2·3 = 6. Each cycle has length at least four, so H is a single six-cycle. Its equations force scaled weight 1/2 on each root: successive weights two places apart add to one, and each parity class has three positions. Every vertex of G then has exactly two neighbours among these six roots. This identifies a concrete boundary case still requiring analysis.

The finite reduction narrows this obstruction to two root configurations. A further argument constructs sparse halves for an infinite family at the boundary. [Root configurations](ONE_THIRD_OCCURRENCES.md) · [Ordered six-cycle components](ORDERED_HEXAGON_HALVES.md)
