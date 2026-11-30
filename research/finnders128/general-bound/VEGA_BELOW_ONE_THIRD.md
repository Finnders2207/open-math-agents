# Vega graphs below one third and the remaining root configurations

For some absolute ε>0, every proper Vega blow-up with minimum degree at least (1/3−ε)n has a sparse half. The assertion holds uniformly in the index and all four variants. A sparse half means floor(n/2) vertices spanning at most n²/50 edges.

## The apex populations

Write i≥2 for the Vega index, μ,ν∈{0,1} for the deletions, and k=9i−6−μ−ν. The positive regular weights ω satisfy Aω=k1 and sum to 3k−1, where A is the host adjacency matrix. The six crown weights grow by three per index and their smallest is at least 3i−4. These are the regular weights of Łuczak, Polcyn and Reiher. [Fact 4.2 and the construction](https://arxiv.org/html/2002.01498v2) · [Exact projection](VEGA_FINITE_REDUCTION.md)

For a proper population w and degree lower bound 1/3−η let d=Aw. Then all dⱼ−1/3+η are nonnegative and

    Σⱼ ωⱼ(dⱼ−1/3+η) = 1/3+(3k−1)η.

Each core vertex and each crown vertex sees exactly two crown vertices, and each surviving apex sees exactly three. Thus summing the six crown degrees gives two plus the combined population t of the surviving apices. In particular,

    t ≤ (1/3+(3k−1)η)/(3i−4).

After deleting the apex fibres the remainder has a proper three-colouring. Use labels 0,1,2 on the three independent core intervals and label both crown vertices paired with interval j by j+1 modulo three. Each crown-to-core edge meets its own interval and each crown-to-crown edge joins distinct interval labels. Restoring the apices in arbitrary parts creates at most tn² within-part edges.

If a counterexample sequence has η→0 and i→∞, the displayed bound gives t→0. The theorem for approximate three-colourings gives a contradiction. For bounded index pass to a constant host and a convergent population subsequence. Properness before passage to the limit ensures that every row of the limiting population still has degree at least 1/3, even at a zero-mass fibre. At indices two through six the finite certificates on this polytope have a uniform strict margin below 1/50. For any fixed larger index the tail certificate also has a strict margin. In the latter case the projection inequalities at the limit hold on the closed degree polytope by their derivation from all the row inequalities. The tail certificate bounds the actual costs using the density of a pair of core intervals; along the sequence one may fix the designated pair and take convergent block densities, assigning zero to densities on empty pairs. Alternatively use the limiting full host population itself and its induced pair densities. Minimum fractional half cost is continuous on the finite host simplex, since profiles on nearby populations can be trimmed and refilled by at most their population distance. Consequently a limiting population with the strict saving contradicts the sequence. [Approximate colourings](APPROXIMATE_THREE_COLOURS.md) · [Finite and tail certificates](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

## A finite choice of obstructions below the boundary

Let G be a counterexample with minimum degree at least (1/3−η)n, for all sufficiently small absolute η≥0. Extend it to a maximal triangle-free graph on the same vertices. By the strong Brandt–Thomassé theorem of Łuczak, Polcyn and Reiher, the extension cannot have their property D₄. Such maximal graphs are precisely of the Andrásfai or Vega blow-up forms in the forward implication needed here. Both cases have sparse halves under our degree hypothesis. [Definition 1.1 and Theorem 1.2](https://arxiv.org/html/2406.10745v1)

There are therefore 3m vertex occurrences, with 1≤m≤4, such that no vertex sees more than m of the occurrences in the extension. Counting incidences gives at most 3mηn vertices seeing fewer than m, since the total deficit from mn is at most 3mηn. Each root has degree between (1/3−η)n and (1/3+(3m−1)η)n by subtracting the other roots' minimum degrees from mn.

Remove the deficient vertices and label every remaining vertex by its m-element set of adjacent occurrences. Adjacent vertices have disjoint labels. This is a homomorphism into the Kneser graph KG(3m,m), whose vertices are the m-subsets of a fixed 3m-set with adjacency for disjoint sets. In the case m=1 the remaining graph has a proper three-colouring. Returning at most 3ηn vertices would give a partition of the original graph with at most 3ηn² within-part edges, which the approximate-colouring theorem rules out for sufficiently small η. Thus the possible values of m reduce to 2, 3 and 4.

In particular every such counterexample becomes homomorphic to one of KG(6,2), KG(9,3) or KG(12,4) after removing at most 12ηn vertices. This holds for the original graph as well, by restricting the homomorphism of its maximal extension. The fractional colouring on the remaining vertices has exactly unit coverage: assign weight 1/m to each of the 3m independent classes of vertices whose labels contain a given occurrence. Below the exact threshold the root occurrences themselves may be deficient, so their induced occurrence graph need not be regular. Determining which positive-mass label systems can actually occur is the remaining issue in this reduction.
