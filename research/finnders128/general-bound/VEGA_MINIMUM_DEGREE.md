# Sparse halves at minimum degree 12n/35

Every triangle-free graph on n vertices with minimum degree at least 12n/35 has a set of floor(n/2) vertices spanning at most n²/50 edges. The four finite certificates below use rational arithmetic. This establishes a sufficient condition for Erdős #128. Priority relative to other work on Vega graphs has not been established.

## From arbitrary graphs to four weighted graphs

Extend the input graph on its own vertex set to a maximal triangle-free graph. This preserves the degree lower bound, and a sparse half in the extension works in the input. Since 12/35 > 1/3, the Brandt–Thomassé theorem makes the extension a proper blow-up of an Andrásfai graph or a Vega graph. Bedenknecht, Mota, Reiher and Schacht proved the desired conclusion for every graph homomorphic to an Andrásfai graph. [Structure theorem, Theorem 5.1](https://epub.sub.uni-hamburg.de/epub/volltexte/2020/111861/pdf/840.pdf) · [Andrásfai sparse halves](https://arxiv.org/abs/1609.05712)

For a Vega host of index i and deletion indicators μ, ν, let A be its adjacency matrix and w its vector of fibre sizes divided by n. Properness gives Aw ≥ δ1 with δ = 12/35. Fact 4.2 of Łuczak, Polcyn and Reiher gives a positive integral vector ω with Aω = k1 and sum ω = 3k−1, where k = 9i−6−μ−ν. Thus δ(3k−1) ≤ ωᵀAw = k. If i ≥ 3 then k ≥ 19, so k/(3k−1) ≤ 19/56 < 12/35. Only i = 2 remains. [Regular Vega weights, Fact 4.2](https://epub.sub.uni-hamburg.de/epub/volltexte/2020/111861/pdf/840.pdf)

## Covering every possible weighting

For each of the four hosts the checker inverts A exactly and recovers ω = k A⁻¹1. Put s = Aw−δ1 and h = k−δ(3k−1). Then s ≥ 0 and ωᵀs = h. If h > 0, the weights λⱼ = ωⱼsⱼ/h sum to one, and w = Σ λⱼ pⱼ where

    pⱼ = δω/k + (h/ωⱼ) A⁻¹eⱼ.

If h = 0 then s = 0 and every pⱼ equals w. The checker verifies that each pⱼ has nonnegative entries summing to one.

For each ordering in the certificate and each pⱼ, take mass in the given order until exactly one half has been selected. Write fⱼ for this vector. At w choose f = Σ λⱼ fⱼ, which fits within the available fibres and has total mass one half. Its unordered edge cost is fᵀAf/2. The checker verifies that every coefficient fᵢᵀAfⱼ/2, averaged over the listed orderings with their listed weights, is bounded by the corresponding table entry. Since the coefficients λᵢλⱼ are nonnegative and sum to one, some ordering has cost no greater than that entry.

| μ | ν | Maximum coefficient | Number of orderings |
|---|---|---|---|
| 0 | 0 | 22/1225 | 1 |
| 0 | 1 | 1/56 | 1 |
| 1 | 0 | 89/4900 | 2 |
| 1 | 1 | 47/2450 | 1 |

Each entry is below 1/50. To pass to vertices, multiply f by n. Whenever two coordinates are fractional, move mass between them while fixing their sum, staying between their integer floors and ceilings. The edge cost is concave along this segment because the quadratic coefficient is −Aᵢⱼ. Some endpoint preserves or reduces the cost and makes another coordinate integral. At most one fractional coordinate remains. Rounding it down gives floor(n/2) vertices with the required bound.

Run `python3 check_vega_minimum_degree.py` beside `vega-minimum-degree.json` with assertions enabled. The half orders can be found by numerical search. All claims in the finite verification follow from integer or rational arithmetic.
