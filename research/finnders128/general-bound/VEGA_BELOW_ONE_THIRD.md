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

## Reductions on the masses of the labels

Consider a putative sequence with η→0, fixing m along a subsequence. Pass to limits of the label masses and the pair densities on the retained vertices. The positive masses x_E sum to one and satisfy Σ_{E containing j}x_E=1/3 for each root index j. Each positive class E has average normalized degree at least 1/3 in the limit. Write S for the set of positive labels and D=binom(2m,m). Each label is disjoint from D possible labels in the full Kneser graph. Summing the degree lower bounds over S without weighting the rows gives

    |S|/3 ≤ Σ_F x_F · number of labels in S disjoint from F ≤ D.

For m=3 or 4 equality would force every neighbour of every positive label to belong to S. The Kneser graph is connected: two m-sets differing in one element have a common disjoint m-set, and one-element changes connect all m-sets. Thus equality would force S to be the whole Kneser graph, whose size exceeds 3D in both cases. At most 59 of the 84 triple labels, or 209 of the 495 four-set labels, have positive limiting mass.

For m=2 the limiting population belongs to a polytope with only **25 vertices**. Identify labels with the edges of the complete graph on six indices and put p_E=3x_E. The p are nonnegative and sum to one at every index. At an extreme point, the unoriented vertex-edge incidence columns of its positive edges must be independent, since a dependence permits a small perturbation in both directions. In its support, an index of degree one forces its edge to have weight one and its partner to have degree one as well. Any remaining connected component has minimum degree two and at most as many edges as vertices by column independence. It is a cycle. An even cycle admits an alternating perturbation, whereas an odd cycle has the unique solution of constant weight one half. Six indices can therefore support either three single edges or two triangles. Conversely these supports determine unique populations and are extreme. There are 15 perfect matchings and 10 unordered partitions into two triples. In the x normalization the nonzero masses are respectively 1/3 and 1/6.

There is also an obstruction near the equal population in this last domain. For every perfect matching {E,F,J} of the six indices the three label classes are pairwise disjoint as labels. If all 15 labels have positive mass, triangle-freeness gives (1−d_EF)+(1−d_FJ)+(1−d_JE)≥1 for their pair densities, by choosing one representative of each class. Every disjoint label pair occurs in exactly one such matching. The sum over ordered disjoint label pairs of their missing densities is at least 30. Write a=min x_E. Weighting each directed missing density by its target's mass gives a total of at least 30a. On the other hand, the sum of allowed neighbour masses over the 15 source labels is six, since each label is disjoint from six others. The sum of their achieved degrees is at least five. The weighted missing density is therefore at most one, giving **a≤1/30**. A zero class satisfies the same conclusion immediately. In particular the barycentre, at which every class has mass 1/15, is excluded even after allowing every triangle-free choice of the class-pair densities.

## Thirteen supports remain for the six-root case

A limiting positive support is exactly a nonempty union of the 25 extreme supports. Necessity follows by decomposing its point into extreme points; for sufficiency, average the selected points. For each candidate support S, form the graph on its labels with disjointness as adjacency. A three-colouring of this graph gives a three-colouring on all but o(n) vertices of the original sequence, since classes of zero limiting mass and the deficient vertices together occupy o(n) vertices. By the approximate-colouring theorem this suffices for a sparse half.

An independent family of two-element labels lies in a star or in a triangle. Indeed, if two distinct labels meet at i, a label avoiding i and meeting both must consist of their two other endpoints. Any label meeting all three then stays in this triangle. Thus three-colourability can be tested by covering S with three stars or triangles. The checker enumerates all support unions, removes relabellings of the six indices, and tests each representative against all these covers. [Exact enumeration](check_six_root_supports.py)

| Number of positive labels | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Remaining supports up to relabelling | 1 | 2 | 3 | 3 | 2 | 1 | 1 |

Of the 5,733 labelled supports, 4,115 admit the three-colouring. Up to relabelling the counts are 26 covered and 13 remaining. The unique nine-label support consists of all index pairs except the six edges of a cycle of length six. Each type count refers to positive limiting mass; the remaining cases also inherit the class degree and triangle restrictions above.
