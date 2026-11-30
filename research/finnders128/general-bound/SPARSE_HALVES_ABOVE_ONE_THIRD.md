# Sparse halves above minimum degree n/3

**Theorem.** Let G be a triangle-free graph on n vertices. If every vertex has more than n/3 neighbours, then some set of floor(n/2) vertices spans at most n²/50 edges.

The proof covers arbitrary orders and does not impose a colouring, symmetry or regularity assumption. It uses two published structural results and two exact rational certificates. The unrestricted conjecture also asks about graphs with minimum degree at most n/3. The assertion here concerns the strict inequality. [Original problem](https://www.erdosproblems.com/128)

## Proof

Extend G to a maximal triangle-free graph on the same vertices. Its minimum degree is still greater than n/3. By the Brandt–Thomassé theorem the extension is a proper blow-up of an Andrásfai graph or a Vega graph. Bedenknecht, Mota, Reiher and Schacht settled the Andrásfai case. Any sparse half in the extension remains one in G. [Structure theorem, Theorem 5.1](https://arxiv.org/html/2002.01498v2) · [Andrásfai case](https://arxiv.org/abs/1609.05712)

For Vega graphs of index at least seven, the populations of the fibres project to eleven group sizes. The special degree rows are the same on these groups for every index, and the canonical regular weights control the coefficients. Triangle-freeness bounds the crossing density of at least one of the three core pairs by 2/3. The projection and the ensuing 71 exact cell checks establish the required bound already at minimum degree n/3 for every such proper blow-up. [Projection, certificate construction and rounding](VEGA_FINITE_REDUCTION.md)

It remains to consider the four variants of each index from two through six. For one such host let A be its adjacency matrix and w its nonnegative vector of fibre masses with sum one. We prove the weighted assertion on the entire polytope Aw ≥ 1/3, where the scalar on the right denotes the constant vector. In the application all masses are positive, so this inequality follows from the minimum degree. At the boundary of the computed polytope we keep the same inequalities, including at zero-mass vertices.

Put k = 9i−6−μ−ν. The checker inverts A and verifies Aω = k1 and Σω = 3k−1 for the positive vector ω = k A⁻¹1. Before imposing nonnegativity of the individual masses, the degree inequalities and normalization describe the simplex with vertices

    pⱼ = (ω/k + A⁻¹ eⱼ / ωⱼ)/3.

Indeed the coefficients of any population in this simplex are λⱼ = 3ωⱼ((Aw)ⱼ−1/3). They are nonnegative, sum to one, and yield w = Σ λⱼ pⱼ. Conversely each pⱼ has the asserted degree profile. In particular these simplex vertices are affinely independent.

Intersect this simplex successively with the half-spaces wⱼ ≥ 0. In each step keep vertices on the positive side and boundary, and intersect each edge crossing the cutting hyperplane with that hyperplane. These are all vertices of the intersection: a new vertex lies in the relative interior of an old edge, since cutting a face of dimension at least two through its relative interior leaves positive dimension. To test adjacency, take the constraints tight at both endpoints. They define the minimal common face. Its only vertices are the two endpoints exactly when it is an edge. The verifier reconstructs the vertex list and tight sets from scratch, using exact fractions throughout.

Each of the twenty resulting polytopes has between 11 and 39 vertices. Several require subdivisions. To split the convex hull of an arbitrary list of points, take the midpoint of two listed points and replace either endpoint with it. The two resulting hulls cover the parent: in any convex representation of a point, match as much of the two endpoint coefficients as possible and replace the matched mass by the midpoint. This argument also covers lists that are affinely dependent.

Each leaf gives a positive integer mixture of rules. A rule supplies, for each listed population pᵢ, an order in which to fill its fibres until the chosen mass is exactly one half. The order is allowed to depend on i. The resulting vectors fᵢ satisfy 0 ≤ fᵢ ≤ pᵢ. If w = Σλᵢpᵢ, the interpolated vector f = Σλᵢfᵢ is a half that fits w. Its edge cost is Σλᵢλⱼ fᵢᵀAfⱼ/2. For each pair i,j the checker bounds the average of this coefficient over the mixture. This proves that at least one rule gives the required half at w.

There are 41 leaves in the finite check. Their largest verified coefficient is 43199/2160000, strictly below 1/50. Combining the two verifications covers every Vega index at minimum degree at least n/3. Rounding the fractional profile by pairwise transfers as in the projection proof yields the finite vertex set. This completes the theorem.

## A strict bound for four-chromatic graphs

The largest mixed coefficient across all Vega certificates is 232559/11628000, exactly 1/11628000 below 1/50. Thus if G has chromatic number at least four and minimum degree greater than n/3, it has a floor-sized half spanning at most (1/50 − 1/11628000)n² edges. Indeed, any maximal triangle-free extension of G still needs at least four colours and hence cannot be a blow-up of a three-colourable Andrásfai graph. In particular, equality examples in the strict minimum-degree range must be three-colourable.

At minimum degree exactly n/3, a minimax argument yields further cases. In particular the conclusion holds if at most five vertices have degree n/3, or if those vertices induce a forest. [Boundary proof](ONE_THIRD_BOUNDARY.md)

## Reproduction and scope

With Python 3.10 or newer, run both commands with assertions enabled in the extracted directory:

    python3 check_vega_finite.py
    python3 check_vega_tail.py

The two checkers use only the Python standard library. Neither calls an optimizer or reads a precomputed list of feasible vertices. The proof relies on the stated literature inputs; the scripts certify its finite arithmetic parts. Bispo and collaborators have also studied sparse halves for particular Vega-related hosts. This work makes no claim about priority and has not undergone peer review. [Related thesis](https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/en.html)
