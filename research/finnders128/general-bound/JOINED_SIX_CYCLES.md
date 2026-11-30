# Arbitrary weights on two joined six-cycles

Take two six-cycles. Partition each into its three opposite pairs and match the pairs across the cycles by a bijection. Join both vertices of each pair to both vertices of its partner. Give the twelve labels any nonnegative real capacities of sum one. A selection of mass 1/2 always spans unordered edge mass at most 1/50. This is sharp. The result allows arbitrary class sizes and any deletions of permitted edges in a blow-up.

In the Clebsch support indexing this is the twelve-label graph 0x3ffc. The classes need satisfy no translation, balance or regularity assumption. If five labels inducing a pentagon each have mass 1/5 and all others have mass zero, the minimum is exactly 1/50. For example take labels 0,1,2,7,10 in the included twelve-label ordering. A minimizing profile on that cycle can be rounded to two full labels and half a third; independent full labels and a third with one selected neighbour attain the minimum. Direct enumeration of these choices gives the matching lower bound.

## Proof and reproduction

When an independent set has mass at least 2/5, Razborov's theorem gives the claim by taking blow-ups and extending to real capacities by continuity. Otherwise use the closed weight polytope on which every independent set has mass at most 2/5. Its vertices, faces and an automorphism-reduced subdivision can all be reconstructed from the graph alone, with the supplied list ordering used to break ties. The independent checker reconstructs all 528 polytope vertices and all 61,113 representative simplices. The construction uses 521 distinct points across these representatives. [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406)

On each simplex, each trial prescribes a feasible half at each corner. Extend the trial linearly in normalized barycentric coordinates. This preserves all capacity bounds and total mass. The expected edge cost of a rational mixture of trials is a quadratic form. The verifier checks its homogeneous coefficients against 1/50, sometimes after multiplying by the sum of the barycentric coordinates to use cubic coefficients. A nonpositive excess on every coefficient proves that some trial meets the bound at every point in the simplex. Where needed the certificate first bisects a simplex along an edge and supplies a proof on both resulting pieces. The complete certificate uses 10,656 bisections, 58,268 quadratic leaves, and 13,501 cubic leaves. Its verification uses integer arithmetic throughout.

Extract erdos128_joined_six_cycles.zip into a directory and run the following there with Python 3.10 or newer and assertions enabled:

    python3 check12.py 3ffc certificate-3ffc-full.zip

The required output is COMPLETE for all 61,113 simplices. A graph mapping to the host inherits a fractional half by selecting equal fractions within each preimage. Rounding two fractional vertices at a time and dropping a last fraction if needed gives an ordinary set of floor(n/2) vertices with no increase in cost.
