# Sparse halves through ordered density 3831/20000

Every finite triangle-free graph on n vertices with 2e/n² at most 3831/20000 has a set of floor(n/2) vertices spanning at most n²/50 edges. The [earlier certificate](ADAPTIVE_CUTS.md) covers densities through 191/1000. Three more certificates extend that interval without imposing a degree or coloring condition.

Use unit vertex mass and measure unordered edges in units of n². Write T=1/50, ρ=2e/n² and E=ρ/2. Assume every fractional half has cost greater than T. Fractional rounding down to floor(n/2) and splitting vertices into twins are justified in [the cut argument](BOUNDARY_REPLACEMENT.md).

Suppose an independent set has mass at least a. Trim it to mass a. Its complement R has mass r=1−a, and write c=1/(2r). Choose a half uniformly with marginal c in R, or take its complement. If j is the internal edge mass of R, their costs are c²j and (1−c)²j+(1−c)(E−j). Mixing these trials with weights 1−c and c cancels j and gives expected cost c(1−c)E.

For the third interval use an equitable partition of R into k=10 parts. Its ordered density d exceeds 8T since the uniform half supported on R costs d/8. The [equitable partition lemma](EQUITABLE_PARTITION.md) bounds internal cost, normalized in R, by B/(2k²) for B=1−(k−1)/k². Assign weight one to floor(kc) parts, fractional weight {kc} to one part and zero to the others, then permute the weights uniformly. This preserves the half mass and the marginals. By the covariance calculation in [the cut argument](BOUNDARY_REPLACEMENT.md), each complementary trial saves at least G=r²vg/2 where v=c(1−c)−{kc}(1−{kc})/k and g=(8T−B/k)/(k−1). For the first two intervals take G=0.

Failure requires T<c(1−c)E−G. For an upper density u this requires 4Tr²−(1−2a)u/2+4r²G<0. The exact values below exclude such an independent set. Every vertex neighborhood is independent, so the maximum degree also lies below the certified cap.

| Lower density | Upper density u | Cap a | Exclusion margin |
|---|---|---|---|
| 0.191 | 0.1911 | 0.30 | 49/50000 |
| 0.1911 | 0.1914 | 0.29 | 67/500000 |
| 0.1914 | 0.19155 | 0.278 | 5783272101/156250000000000 |

Run `python3 check_unrestricted_extension.py` with assertions enabled. It checks the margins, the interval endpoints and the [capped flag certificates](CAPPED_DEGREE_DENSITY.md). On each interval it averages the weighted inequalities over each of the 107 isomorphism classes of the 133,501 labeled triangle-free graphs on seven positions. All 107 averages are strictly negative, contradicting the nonnegative expectation under failure. This proves the claimed interval extension. The full conjecture remains open.
