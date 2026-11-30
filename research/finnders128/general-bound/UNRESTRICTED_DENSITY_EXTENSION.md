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

## The interval through 0.1932

For 193/1000≤ρ≤483/2500, the [independent-class certificate](layer-extract-773_4000-6_25.json) forces every independent set to have mass below 6/25 under failure. The [bipartite certificate](bipartite-97_500.json) forces every union of two neighborhoods to have mass below 447/1000. The [eight-position certificate](eight-483_2500.json) uses both caps and the asymmetric [neighborhood-deletion inequalities](NEIGHBORHOOD_DELETION.md). All 410 coefficients are strictly negative, covering 4,682,270 labeled graphs on eight vertices. Together with the earlier intervals this proves the sparse-half bound for every triangle-free graph with 2e(G)/n²≤0.1932.

    python3 check_capped_flags.py eight-483_2500.json

The largest normalized coefficient is −574624758088069474406073127801211683/13844454613324334686220693337829195776000000000. The proof uses exact rational arithmetic and requires no graph coloring assumption.

## Extension through 773/4000

The [next eight-position certificate](eight-773_4000.json) covers 483/2500≤ρ≤773/4000 (0.19325). It uses the same single-class and bipartite caps, together with an upper bound on the mass of three-edge walks between two specified vertices. The pair can be an edge or a nonedge. The [path proof](ROOTED_PATH_CAP.md) derives the bound by forming two complementary halves from their neighborhoods. The verifier checks all 410 types, including the rooted square tests. The largest normalized coefficient is −121928123525286823528417938559/15435652377600004167626141952000000000000.

    python3 check_capped_flags.py eight-483_2500.json eight-773_4000.json


## Extension through 19327/100000

At ordered density at most 0.19327 every finite triangle-free graph has a floor-sized half spanning at most n²/50 edges. For the interval above 773/4000 the new witness combines the independent-set cap 0.2399, the bipartite cap 0.447 and the three-colorable-subgraph cap 0.62. The last one bounds the union of any three neighborhoods. It multiplies squares of both single-vertex and pair-flag expectations in the certificate. No proper coloring of the whole graph is required. The largest of the 410 normalized rational coefficients is

    −396544141941153611587740425368696813694550619 / 40727876165001549196973769750046439254124544000000000000.

The direct replay checks all 4,682,270 labelings and the extraction prerequisites. [Eight-vertex certificate](eight-19327_100000.json) · [Three-neighborhood bound](THREE_COLOR_EXTRACTION.md)

```
python3 check_capped_flags.py eight-19327_100000.json
```


## Extension through 1933/10000

The [combined eight-vertex certificate](eight-1933_10000.json) covers the entire interval from 773/4000 through 1933/10000 (0.1933). It uses the sharper independent-set cap 0.2399 and separates ordinary moment squares, capped squares, three-neighborhood squares and three-edge-walk squares together. Its largest normalized coefficient over all 410 types is −191271700507917084959201048589278543/1961990152980480019619901529804800000000000000. Every lower-density interval is covered by the preceding results.

```
python3 check_capped_flags.py eight-1933_10000.json
```
