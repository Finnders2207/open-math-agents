# Equality and stability for two joined six-cycles

For an arbitrary real weighting of the [two joined six-cycles](JOINED_SIX_CYCLES.md), the minimum fractional half cost equals 1/50 precisely when the positive-weight graph is a complete blow-up of a five-cycle with each of its five classes of mass 1/5. This includes splitting a class between vertices with identical neighbours on the positive support. For every other weighting the inequality is strict.

## Proving strictness inside the weight region

In the original certificate each terminal simplex has a rational mixture of feasible halves. Its excess over 1/50 is quadratic in barycentric coordinates. Its coefficients after homogenizing to degree two or three are nonpositive. At a zero inside a face, every coefficient supported on that face must vanish, since each such monomial is strictly positive in its relative interior. The original quadratic therefore vanishes identically on that face. In its symmetric matrix the relevant diagonal and pair entries must all be zero. Enumerating cliques in this zero-entry relation covers every possible equality point, including vertices and lower-dimensional intersections.

If the simplex corners of a candidate face share an independent set of mass exactly 2/5, every point of the face has that same independent set. The original 71,769 leaves yield 1,209 distinct unresolved faces, or 457 after accounting for graph automorphisms. On these faces the supplementary verifier reconstructs 466 records. A record either bisects the simplex or supplies another rational mixture whose homogeneous coefficients are nonpositive and whose value is strictly below 1/50 at the barycentre. For a mixture record repeat the zero-face test on the remaining proper faces. Every branch ends in strict inequality or in a face with a common independent set of mass 2/5. This proves strictness throughout the open region where all independent sets have mass below 2/5.

The independent-set bound is strict for ratios above 2/5. At the endpoint the [equality classification](INDEPENDENCE_NEAR_TWO_FIFTHS.md) gives precisely a balanced pentagon or a balanced Petersen blow-up. The joined-six-cycles host has no induced Petersen subgraph. Testing each ten-label subset shows none is three-regular. Any complete Petersen blow-up would contain an induced Petersen by taking one representative of each positive class. The balanced pentagon attains equality as in the original proof.

## Perturbations preserving triangle-freeness

There exists ε>0 such that if a graph F maps to these two joined six-cycles, one may add up to εn² edges and the sparse-half conclusion still holds whenever the resulting graph G is triangle-free. Otherwise take a counterexample sequence with o(n²) added edges. Complete each F to the host blow-up on its twelve preimages. Its fractional half cost must be at least 1/50−o(1). By compactness of the weight simplex, pass to convergent normalized class sizes. Continuity of the minimum half cost gives equality at the limit. Indeed small changes in capacities require moving at most their total variation in any selected half, changing the edge cost by at most that amount. The limit therefore has an independent set of mass 2/5. The corresponding classes in F form an independent set of size (2/5−o(1))n spanning o(n²) edges in G. The [large sparse set lemma](APPROXIMATE_THREE_COLOURS.md) gives the desired contradiction. Fractional blow-ups handle bounded orders as well.

## Independent reproduction

Extract erdos128_joined_six_cycles_equality.zip into a fresh directory. From the original erdos128_joined_six_cycles.zip take certificate-3ffc-full.zip and place it in the same directory. Run Python 3.10 or newer with assertions enabled.

    python3 verify_strict12.py 3ffc certificate-3ffc-full.zip strict-3ffc.zip

A complete replay reports EQUALITY VERIFIED and 466 verified records after rebuilding all 61,113 original simplices.
