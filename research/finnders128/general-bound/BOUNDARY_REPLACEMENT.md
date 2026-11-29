# The sparse-half bound through ordered edge density 473/2500

Every finite triangle-free graph of order n and ordered density ρ=2e/n²≤473/2500=0.1892 has a set of ⌊n/2⌋ vertices with at most n²/50 edges. This extends the [seven-vertex proof through 0.188](ROOTED_DENSITY_CERTIFICATE.md). The argument replaces uniform selections on the larger side of a cut with selections retaining the same vertex marginals and smaller internal cost. It holds for irregular graphs and cuts of arbitrary imbalance.

## A bound at each cut

Set T=1/50, k=12 and g=(8T−1/k)/(k−1). Work in units of n for vertices and n² for unordered edges. Assume every fractional half costs more than T. As in the preceding certificate, transferring mass between two fractional vertices and then dropping a last fraction converts a sparse fractional half into the required vertex set. Uniform blow-ups preserve the optimum fractional cost by averaging over twin copies.

The larger side L of a cut has mass r=1/2+h, internal edge mass j, and ordered density d=2j/r² in its own normalization. Write J for the sum of the internal edge masses on the two sides. The uniform half supported on L has cost d/8, so d>8T. Write c=1/(2r).

Partition L into k equal parts with total internal edge mass at most 1/(2k²) in the normalization of L. To do so, repeatedly extract independent parts of mass 1/k (use twin copies if needed). Once this is impossible, the maximum degree remaining is at most 1/k since neighborhoods are independent. If m parts remain, the remaining edges have mass at most m/(2k²); splitting every remaining vertex uniformly over those m parts leaves only a fraction 1/m internal. The case m=0 needs no split.

Assign one to ⌊kc⌋ parts, fraction {kc} to one more part if necessary, and zero to the rest. Permute the assignments uniformly. Their variance is v=c(1−c)−{kc}(1−{kc})/k. Distinct parts have covariance −v/(k−1) because their total is fixed. Thus the expected internal cost falls below the uniform baseline by at least G=r² v(d−1/k)/(2(k−1))≥r²vg/2. Every vertex in L still has marginal c and the selected mass is exactly one half. Complementing every selection gives the same improvement to the complementary half, since the variance and covariances agree. Edges outside L retain their expected contribution in each trial. [Earlier equitable-partition bound](SPARSE_EDGE_DENSITY.md)

The two original uniform half costs are increasing and decreasing affine functions of j with their intersection value (J+ρh)/(2(1+2h)²). Their minimum is at most this value. Both replacement trials therefore give

    2J > 4T−2(u−8T)h+16Th² + 4(1+2h)²G

whenever ρ≤u. Since r²v≥h/2−r²/(4k), we obtain 2J>A−2bh+Ch² with

    A=4T−g/(8k),   b=u−8T−g/2+g/(4k),   C=16T−g/(2k).

In the ranges used here b≥0 and C>0. Completing the square gives 2J>A−b²/C. For any a>0, twice h is at most a+h²/a, giving the alternative 2J>A−ba+(C−b/a)h². These are the rows rcut and rimb. For a root-pattern cut h² is a two-fresh-vertex statistic since it is one quarter of the squared mean of the side sign.

## Two disjoint independent sets

For u≤49/250, every independent set has mass less than 3/10 under failure. In fact applying the two complementary uniform trials to its complement gives β≤u(1−2a)/(8(1−a)²) for independent mass a≤1/2. This is decreasing and at a=3/10 it is at most T. An independent half settles any larger case.

For disjoint independent sets of masses a,b and their intervening edge mass j, mix the two complementary halves rooted on the sets as in the preceding certificate. The expected uniform cost is z(1−z)(ρ/2−j), where r=1−a−b and z=(1/2−a)/r. Hence j<ρ/2−4T<T for the ranges used here. The union must have mass below 1/2 since one could otherwise take a half inside it. Now r≥1/2 and its internal density exceeds 8T. The same randomized replacement with marginal z saves at least g/2 times

    r²v ≥ (1/2−a)(1/2−b)−r²/(4k) ≥ (1/5)(r−1/5)−r²/(4k) ≥ 3/50−1/(16k).

The middle inequality uses both factors being at least 1/5 and summing to r, and the last expression before the bound increases on [1/2,1]. It follows that 2j<u−8T−4g(3/50−1/(16k)). This gives the rbip rows. When two root neighborhoods overlap, discard the overlap from both before applying the calculation: its vertices have no edges to either neighborhood.

## Certificates

Use the earlier proof up to 47/250 and then replay the three adjacent intervals below with assertions enabled. Each uses the same 107 isomorphism classes of all 133,501 labeled triangle-free graphs on seven positions. Sampling with replacement from an arbitrarily large graph is allowed. The positive-square, density and labeled-state averaging arguments are in [the original proof](ROOTED_DENSITY_CERTIFICATE.md). The coefficients are recomputed as exact fractions by [the checker](check_boundary_flags.py). Numerical optimization is used only to discover the weights.

    python3 check_boundary_flags.py roots-7-47-250.json boundary-7-377-2000.json boundary-7-189-1000.json cone-7-473-2500.json

| Lower density | Upper density | Terms | Certificate |
|---|---|---:|---|
| 0.188 | 0.1885 | 106 | [weights](boundary-7-377-2000.json) |
| 0.1885 | 0.189 | 107 | [weights](boundary-7-189-1000.json) |
| 0.189 | 0.1892 | 107 | [weights](cone-7-473-2500.json) |

The largest normalized coefficient on the final interval is −659134876226387090490241/56069091234782378912835244800000. All intervals give strict contradictions to failure.
