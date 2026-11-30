# Balancing an edge cut by comparing the neighbourhoods of its ends

There is a randomized, exactly mass-balanced signed profile for a triangle-free graph H which cuts every edge on any component that is a balanced complete bipartite graph. On a regular H it gives explicit four- and five-cycle bounds. Inside the common exterior of a root edge of the Petersen graph it recovers the sharp sparse half. This supplies a local test for the small-four-cycle regime left by the [density-only residual bound](RESIDUAL_BALANCED_CUTS.md).

Give the vertices of H a uniformly random priority ordering and independent uniform signs. For an oriented edge ux, take the earliest vertex in N(u) ∪ N(x). Give ux that vertex's sign if the winner belongs to N(u), and its negative if the winner belongs to N(x). Write σᵤₓ for the result. These sets are disjoint by triangle-freeness, so σₓᵤ=−σᵤₓ. For finite weighted templates use independent exponential priorities with rates equal to the vertex masses; equivalently, the first vertex of a set is chosen proportionally to its mass.

For a vertex u of normalized degree aᵤ put

    g(u) = ∫_{x in N(u)} σᵤₓ / max(aᵤ,aₓ) dx.

An isolate receives zero. For every outcome |g|≤1 and ∫g=0, the latter by antisymmetry with a symmetric denominator. On a balanced complete bipartite component all edges see the same union and the two shores get opposite signs of absolute value one. No restriction on the sizes of other components is needed.

## Expected cut in the regular case

Suppose H is regular of positive normalized degree h and write c(u,v) for normalized common-neighbour count. Sample a uniformly random oriented three-edge walk x,u,v,y. Set B=c(x,y), A=c(u,y)+c(x,v). The correlation of σᵤₓ with σᵧᵥ is exactly

    K = (A−B)/(4h−A−B).

Indeed the two comparisons use the sets N(u)∪N(x) and N(y)∪N(v). Distinct winners have independent signs. The probability of a common winner in a specified part of the intersection is the mass of that part divided by the mass of the union. Common winners give consistent signs on mass A and inconsistent signs on mass B, since c(u,v)=0. This argument also evaluates the irregular test if 4h in the denominator is replaced by the sum of all four degrees and each walk is weighted by the two reciprocal maximum-degree factors in g. Reversing the second orientation now gives E⟨g,Hg⟩=−h E[K], with adjacency integrated on the normalized vertex space.

Put k=t(C₄,H)/h³ and q=t(C₅,H)/h⁴. Then E[A]=2hk, E[B]=hq. Also B≤h−A/2: c(x,y)+c(x,v)≤h because N(y),N(v) are disjoint, and c(x,y)+c(u,y)≤h by the other root edge. Therefore

    E[K] ≥ max{ (3k−1)/(3−k),   k/(2−k)−q/3 }.             (1)

For the first term decrease K by replacing B with h−A/2, and apply Jensen to (3z−1)/(3−z) at z=A/(2h). For the second write K=A/(4h−A)−B(4h−2A)/[(4h−A)(4h−A−B)]. The factor multiplying B is at most 1/(3h) by B≤h−A/2 and 0≤A≤2h. Jensen gives the displayed result. In particular q≤k, since the largest adjacency eigenvalue is h and Tr(H⁵)≤h Tr(H⁴). The correction k/(2−k)−k/3 is positive. The nonedge codegree inequality k≥h/(1−h) follows from Cauchy–Schwarz on all nonedges, whose mass is 1−h and over which the integral of c equals h². Thus any regular triangle-free H admits a bounded balanced sign satisfying

    −⟨g,Hg⟩ ≥ h² / [3(1−h)(2−3h)].

The resulting complementary halves have average cost at most (h−h²/[3(1−h)(2−3h)])/8. On even orders, minimizing the signed energy by pair transfers rounds it to a genuine bisection. Equation (1) retains more information about a specific graph.

## Applying the test at a root edge

In a d-regular triangle-free graph take a root edge ab. Set A₀=N(a), B₀=N(b), U the remainder, r=1−2d>0, and j the unordered mass of edges between A₀ and B₀ in units of n². Use the sign +1 on A₀, −1 on B₀, and a balanced sign profile on U, with a random global reversal on U to cancel the external linear term. If the induced graph on U is regular of positive degree h normalized by |U|, the result is

    8β ≤ d − 2j − r²h max{(3k−1)/(3−k), k/(2−k)−q/3},

with k,q calculated inside U. One can replace the maximum by the exact walk average E[K]. For an irregular U the same construction uses the degree-weighted correlations directly. An empty residual edge set has zero correction.

On Petersen, d=3/10, every root edge has j=1/20, and U is two disjoint edges. Thus r=2/5, h=1/4, k=1 and q=0, giving 8β≤4/25 exactly. In a regular graph where all edge exteriors are unions of balanced complete bipartite components, even if their component degrees differ, every residual edge is cut. Averaging gives the simple bound β≤(d²−t(C₄)/d)/2, since the mean ordered residual edge mass is d−4d²+2t(C₄)/d. The construction and these criteria apply at every order, including uniform blow-ups.
