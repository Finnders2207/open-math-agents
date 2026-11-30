# Sparse halves under a Clebsch translation

Represent the sixteen Clebsch labels by the even five-bit strings; adjacency means Hamming distance four. Give them arbitrary nonnegative masses w summing to one. A translation pairs v with v XOR t for a nonzero even string t. The unordered edge mass of the cheapest fractional half satisfies

| Hypothesis on w | Upper bound on β |
|---|---:|
| Invariant under a translation of Hamming weight four | 1/64, sharp |
| Invariant under a translation of Hamming weight two | 1/54, sharp |
| Paired mass discrepancies sum to at most 1/14 for a weight-four translation | 1/50 |
| Paired mass discrepancies sum to at most 1/108 for a weight-two translation | 1/50 |

A paired discrepancy is the absolute difference between the two masses, counted once per pair. These results permit empty classes and arbitrary edge omissions. The two translation types exhaust the fifteen nonzero translations. Thus any counterexample on the weighted Clebsch template left by the [induced-path reduction](REGULAR_NO_SIX_PATH.md) must break every translation by the indicated amounts. This includes potential counterexamples among the two twelve-vertex three-colourable templates.

## The four directions crossing an edge translation

Write dᵢ for the mask with ones everywhere except coordinate i. If t=dᵢ, each of the other four coordinate signs sⱼ changes under t. For invariant weights they have mean zero. Each sign gives two complementary halves, and only edges in direction dⱼ have endpoints of the same sign. Choosing the cheaper half costs at most half the total edge mass in that direction.

Quotient the labels by the pairs of t. The coordinate i partitions the eight pairs into two sides of four pairs each. Every pair on one side is joined to every pair on the other side by a perfect matching between the two pairs. Indeed the four remaining directions go to four distinct opposite pairs. With equal weights inside pairs the unordered mass of all these crossing edges is XY/2, where X,Y are the side masses. Some direction has at most a quarter of that cost, so β≤XY/16≤1/64. For uniform weights every eight-set spans at least four edges; the checker enumerates the eight-sets. Pairwise concave rounding allows an optimum to be taken as an eight-set.

For arbitrary weights denote the total discrepancy by δ and its two side contributions by δₓ,δᵧ. Write ρ for the ordered edge density and ρᵢ for its contribution from direction dᵢ. Between two pairs of masses a,b and signed differences h,k, the two matching edges have total mass (ab±hk)/2. Consequently ρ−ρᵢ≤XY+δₓδᵧ≤(1+δ²)/4.

Let μⱼ be the w-mean of sⱼ and sum L=Σ|μⱼ|, T=Σμⱼ² over the four directions j≠i. Every such sign changes across t, so L≤4δ. Use the two halves formed from gⱼ=(sⱼ−μⱼ)/(1+|μⱼ|), with occupancy fractions (1±gⱼ)/2. The cheaper-orientation calculation from the [five-cut inequality](CLEBSCH_SURJECTIVE_HALVES.md) works for any subset of coordinates and here gives

    4β(4+2L+T) ≤ (ρ−ρᵢ)+ρL.

Indeed on each edge the sum of sign products over these four coordinates is −4 in direction i and −2 otherwise. When the centered quadratic costs are expanded, the degree covariance contributes a nonpositive term after taking the cheaper orientation for each coordinate, exactly as in the five-cut proof. If any neighbourhood has mass at least 2/5, the [independent-set theorem](https://arxiv.org/pdf/2104.09406) gives a sparse half. Otherwise ρ≤2/5. Subtracting (2/25)(4+2L+T) from the right gives at most (1+δ²)/4+(24/25)δ−8/25, which is negative for 0≤δ≤1/14.

## Eight arbitrary masses for a distance-two translation

Permuting coordinates, take t=3 in binary integer notation. Use the four representatives 0,24,20,12, first as they stand and then translated by 30. Pair each with its translate by 3. The resulting eight pairs form two layers, each with four columns. Inside a layer the graph is a bipartite crown: vertices of opposite parity and different columns are adjacent. Between corresponding columns in opposite layers all four edges are present; these are the only inter-layer edges. The verifier checks this description against the Hamming-distance definition. Equal weights inside each pair allow eight otherwise arbitrary pair totals.

Order these totals from largest to smallest. On each order simplex every weight vector is a convex combination of uniform distributions on the eight successive nonempty prefixes. Indeed for ordered totals a₁≥⋯≥a₈ and a₉=0 the coefficient of the prefix of length j is j(aⱼ−aⱼ₊₁). Simultaneous column permutations and layer exchange preserve edges, leaving 840 orders up to symmetry. The checker explicitly accounts for all 40,320 orders.

Represent a vertex of a weight simplex by eight nonnegative integers p with sum D. Each individual class in pair i has mass pᵢ/(2D). An integer vector z with 0≤zᵤ≤pᵢ and Σzᵤ=D gives a half. If the simplex vertices have halves zₐ in these local units, interpolate the normalized halves with the same coefficients as the population vector. For vertices a,b the mixed cost is zₐᵀAzᵦ/(8DₐDᵦ). Thus it suffices to show 27 zₐᵀAzᵦ≤4DₐDᵦ for every pair of vertices, possibly after averaging several profile choices using positive integer multiplicities. Some leaves elevate the cost polynomial to degree three by multiplying by the sum of the simplex coefficients, which is one, and checking every resulting coefficient. Every subdivision replaces either end of an edge by the same interior point. The two children exhaust the parent simplex. Most subdivisions use midpoints; twelve use the normalized sum of two integer population vectors, allowing the cut to pass exactly through an extremal population.

There are two direct shortcuts. If an independent set has mass at least 41/100 throughout a simplex, Razborov's bound β≤α(1/2−α)/2 for 3/8≤α≤1/2 gives β≤(41/100)(1/2−41/100)/2<1/54; at α≥1/2 there is an independent half. For the other shortcut let xᵢ,yᵢ be the pair totals on the two layers. Taking one bipartition class in each layer gives an exact half with cost Σxᵢyᵢ/4. Its quadratic coefficients can be checked directly over the simplex. [Independent-set bound, Theorem 3.6](https://arxiv.org/pdf/2104.09406)

The [standard-library checker](check_clebsch_translations.py) and its [compressed certificate](clebsch_translation_proof.txt.gz) verify these alternatives throughout. Candidate profiles and mixtures were found by numerical search. Every accepted profile, mixture, subdivision and bound is verified by integer arithmetic. To replay, place the two files together and run `python3 check_clebsch_translations.py` with assertions enabled.

## Sharpness for the distance-two translation

In the two layers take per-vertex weights (2,2,2,0) and (1,1,1,0), using the indicated weight on both vertices in each pair. This is an 18-vertex graph after replacing labels by independent vertices of the given multiplicities. Its least nine-vertex edge count is exactly six, giving 6/18²=1/54. To verify the lower bound, transfer mass between any two partially occupied classes. Along such a transfer the edge cost is affine or concave, so at least one endpoint of the feasible interval costs no more. An optimum therefore has at most one partial class. The checker enumerates all 4,096 full-class masks on the twelve positive classes and every possible remaining partial class, and recovers the minimum six. Thus this same example also determines the sharp bound for the paired, translation-invariant two-six-cycle family, with no assumptions about the relative sizes of the two cycles.

This is the unique equality weighting for the distance-two translation, up to permutation of the four columns and exchange of the layers. In a certified quadratic or cubic upper bound, all coefficients of the excess over 1/54 are nonpositive. If a population attains equality, every simplex vertex used with a positive coefficient must therefore have zero diagonal excess. The checker examines each such face. In the normalized coordinates of the order representatives, the only possibilities are the extremal weighting above, the uniform distribution on the same twelve labels, or a face supported on pairs X₀, X₁ and Y₀. In the uniform twelve-label case, taking X₀, X₁ and Y₂ costs two edges out of 12², strictly below 1/54. The three-pair support is bipartite, so it has an independent half. The independent-set leaves give a strict bound. This proves uniqueness. Compactness then implies that any sequence of invariant weights with cost tending to 1/54 approaches this finite orbit of extremizers.

## Transfer to unequal paired weights and graph edits

The following transfer bound applies to any reference host. Suppose the actual triangle-free graph has a fractional core f of mass s=1/2−h and cost at most c, where 0≤h≤1/2. If its independence ratio is below 2/5, its maximum normalized degree M is below 2/5. Let ρ be its ordered edge density. Refill by taking a fraction p=2h/(1+2h) of each remaining capacity. The new half is (1−p)f+p1 in occupancy-fraction notation. Expanding its cost gives

    β ≤ (1−p)²c + p(1−p)Ms + p²ρ/2
      = [c+Mh−2h²(M−ρ)]/(1+2h)²
      ≤ (c+Mh)/(1+2h)².

Only the mixed term uses the degree bound, since the integral of the degree over the core is at most Ms. In particular c+(8/25)h≤1/50 suffices: c+Mh≤1/50+(2/25)h≤(1+2h)²/50. If the independence ratio is at least 2/5, the independent-set theorem already supplies the half.

For a distance-two translation average the two masses in every pair. The total variation distance to the actual weighting is δ/2. Take the symmetric half of cost at most 1/54, then trim each occupancy to its actual capacity. This loses at most δ/2 mass. The transfer bound gives the 1/108 result even when individual pair discrepancies have arbitrary signs and magnitudes.

More generally, let E be the number of edges outside the permitted Clebsch label pairs in a triangle-free graph, divided by n². The trimmed half can be selected proportionally within each actual class, so its cost is at most 1/54+E. Consequently

    E + (4/25)δ ≤ 1/675

suffices for the sharp sparse-half conclusion under a distance-two translation. This permits missing allowed edges. Moving occupancy between two fractional vertices makes edge cost affine or concave, so rounding gives a set of floor(n/2) vertices at no additional cost.

## Eight arbitrary classes in one cube

A separate asymmetric family has the sharp bound 1/64. In the four-column model, make the eight labels of the first bipartite cube equal and give the eight labels of the other cube arbitrary masses. Write X,Y for their total masses. Take either bipartition class from the first cube, of mass X/2. In the second cube at least one bipartition class has mass at least Y/2, so take Y/2 from it. Each selected vertex there sees exactly one selected first-cube label, of mass X/8. Both selections are independent inside their respective cubes. Hence β≤XY/16≤1/64, with equality possible on uniform Clebsch. If the permitted label pairs have missing edges the same upper bound holds.

More generally, if some bipartition class of the first cube permits selecting X/2 mass with no individual label contributing more than b, the same construction gives β≤bY/2. The condition can be checked by capping each label mass on that side at b and summing. This supplies a test for fully asymmetric populations as well.

More generally individual labels in both cubes may be arbitrary if each pair total is at most 8/25 of the mass of its cube. Equal pair totals within each cube give the sharp 1/64 with any splitting of all eight pairs. [Two bipartite parts](TWO_BIPARTITE_PARTS.md)

## One freely split pair in each layer

For a distance-two translation the sharp 1/54 bound still holds when one opposite pair in each crown layer splits its mass arbitrarily. All pair totals can vary. In one layer, exchanging the two signs everywhere is an automorphism fixing the opposite layer pointwise. If all other pairs in this layer split evenly, it induces both permutations of the exceptional pair and preserves all exterior capacities. Replacing that pair's equal capacities by an arbitrary split can only improve the half by the [majorization comparison](CLEBSCH_PETERSEN_SHELL.md). Apply this separately in both layers. The symmetric extremizer remains in the family, proving sharpness.

Consequently the earlier condition E+(4/25)δ≤1/675 may use the sum of pair discrepancies after discarding the largest discrepancy **in each layer**. Equalize only the other pairs for the reference weights, then clip and refill. For a distance-four translation, exchanging all pairs simultaneously is an automorphism, so one freely split pair preserves the sharp 1/64 bound. There the same transfer gives E+(4/25)δ′≤7/1600 with δ′ the sum after discarding the single largest discrepancy.
