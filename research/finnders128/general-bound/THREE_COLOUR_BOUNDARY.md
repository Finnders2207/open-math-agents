# Sparse halves at minimum degree one third

Every triangle-free graph on n vertices with minimum degree at least n/3 has a set of floor(n/2) vertices spanning at most n²/50 edges. The remaining part of the proof was the three-colour case with both cyclic and acyclic vertices. The other chromatic numbers were treated in the four-colour boundary argument, using the four-colourability theorem of Li and Li. This note gives the three-colour proof. [Four-colour case](FOUR_COLOUR_SPARSE_HALVES.md) · [Li and Li](https://arxiv.org/abs/2609.24097)

Fix a proper colouring by the residues modulo three. Give edges the cyclic orientation from i to i+1. If the orientation has no directed cycle, a topological order gives a homomorphism to an Andrásfai graph, which has the required sparse half by Bedenknecht, Mota, Reiher and Schacht. Henceforth assume there is a directed cycle. We use normalized vertex counts, with total mass one. [Homomorphism construction](ORDERED_HEXAGON_HALVES.md) · [Andrásfai theorem](https://arxiv.org/abs/1609.05712)

## A component that fixes the sizes of six classes

For an oriented edge x→y, let its gap be the mass in the third colour adjacent to neither endpoint. Triangle-freeness makes the two neighbourhoods in that colour disjoint. On a directed cycle of length 3k, summing the gaps gives k minus the sum of the normalized degrees of its vertices. Indeed each third colour occurs k times, and the subtracted terms are each vertex's incoming and outgoing degrees once each. At minimum degree one third this forces all the gaps on the cycle to vanish and all its vertices to have degree one third.

In a nontrivial strongly connected component, every internal arc is on a cycle. For each triple of its vertices of different colours the edge count is zero or two. The parity and exterior-neighbour argument therefore applies: the component consists of two signs in each of the three colours, with exactly the opposite signs of different colours adjacent. Each outside vertex sees both signs of one complete colour in the component, either sending all its arcs to the component or receiving all its arcs from it. For completeness, the parity follows by using the zero gap on an edge. An exterior vertex cannot send and receive an arc without belonging to the component. On any internal edge between the two other colours it sees exactly one endpoint. Every internal vertex has incoming and outgoing internal arcs, so the exterior vertex must see every member of the appropriate colour. [Detailed sign construction](ORDERED_HEXAGON_HALVES.md)

Take a largest nontrivial component K of mass s. Its size also dominates the singleton components. Choose one representative of each sign in each colour. Outside K, let Wᵢ consist of the vertices seeing the two representatives of colour i. Each Wᵢ is independent. Write aᵢ for its mass and z=1−s for the mass outside K. Inside K write Uᵢ,Vᵢ for the two signs of colour i. Masses uᵢ,vᵢ satisfy

    aᵢ + Σⱼvⱼ − vᵢ = 1/3,     aᵢ + Σⱼuⱼ − uᵢ = 1/3.

These are the degrees of the Uᵢ and Vᵢ representatives. Summation and substitution give uᵢ=vᵢ=yᵢ=aᵢ+(1−3z)/6. A Wᵢ vertex can meet only Uᵢ,Vᵢ inside K. All opposite-sign pairs across distinct crown colours are permitted.

## Cutting the exterior into two ordered parts

Order the strongly connected components topologically. Move the prefix before K to the end and decrease its colour labels by one modulo three. This is another proper colouring: a crossing edge from old colour i in the prefix to i+1 in the suffix now goes from i+1 to i−1 in the new forward order. Internal arcs and components of each piece are preserved. Now K comes first and every exterior vertex of Wᵢ has new colour i+1. Thus the W labels themselves give the same cyclic orientation outside K.

If z≤13/20, keep the whole exterior as a single tripartite block. Otherwise split the ordered exterior components into a prefix P and suffix Q, each of mass at most one half of the original graph. Such a cut exists because the allowed interval for the prefix mass is [z−1/2,1/2] and has width 1−z=s. Each increment is at most s. Between the parts the only possible edges go from Pᵢ to Qᵢ₊₁. Each part has three independent classes. By cyclic relabelling and, when necessary, reversing the exterior order, swapping P,Q and reflecting the labels, we may sort the three aᵢ increasingly. The single-block case allows any permutation directly.

## The two finite population domains

In the large-component case take x=(a₀,a₁,a₂). Require x≥0, z=Σx≤13/20, y≥0 and y₀≤y₁≤y₂. In the small-component case take x=(P₀,P₁,P₂,Q₀,Q₁,Q₂), with aᵢ=Pᵢ+Qᵢ. Require x≥0, y≥0, ordered y, z≥13/20, ΣP≤1/2 and ΣQ≤1/2. The full population is (x,y,y) in both cases. The second domain even allows zero mass in K, which is useful in limits.

Inside a tripartite block, the three pairwise edge densities sum to at most two, by sampling one vertex from each class. An empty class can have its incident densities set to zero. Thus the density matrix is bounded by a convex combination of the three matrices obtained by deleting one pair from the complete tripartite template. With two blocks, take the product of the two mixing distributions, obtaining nine matrices. Between blocks and on the crown retain all permitted edges. [Density argument](FOUR_COLOUR_SPARSE_HALVES.md)

For each population the certificate gives a distribution of fractional half selections that works on all the corresponding matrices at once. It uses the same selections, mixing weights and interpolation for every matrix. Consequently it also works on their convex combination and on the actual density matrix. Selecting the indicated fraction uniformly within each class achieves exactly the cost expressed by that matrix. The usual pairwise rounding on the original graph gives an integer half. [Interpolation and rounding](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

The checker enumerates the vertices by exact supporting-plane intersections. The first domain has six vertices. The second has sixty. To subdivide the latter, choose the first vertex of a face in a fixed ordering and cone it over every facet of that face omitting the chosen vertex, recursively. The cone union covers the face by extending rays from the chosen vertex to its boundary. Every facet is obtained by intersection with an original supporting hyperplane, so retaining the maximal proper intersections that omit the vertex suffices. The resulting 342 simplices each have seven vertices. Subsequent midpoint subdivisions and rational half-selection checks are the same as in the four-colour proof.

Run `python3 check_mixed_three_colour.py` with assertions enabled in the accompanying directory. Each individual matrix bound is strictly below 1/50. Since there are finitely many certificates, this provides a uniform strict margin whenever the cyclic case occurs. The acyclic case uses the original Andrásfai bound, which permits equality.

| Exterior blocks | Starting cells | Verified leaves | Largest coefficient |
|---|---:|---:|---:|
| One | 1 | 5 | 2279/114048 |
| Two | 342 | 5274 | 3455977/172800000 |

The larger of these bounds leaves a margin of 23/172800000 below 1/50.
