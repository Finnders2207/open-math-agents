# A finite reduction of sparse halves above minimum degree n/3

Every proper blow-up of a Vega graph of index i ≥ 7 with minimum degree at least n/3 has a set of floor(n/2) vertices spanning at most n²/50 edges. Consequently the case of Erdős #128 with minimum degree strictly greater than n/3 reduces to weighted blow-ups of twenty explicit hosts: the four Vega graphs of each index from 2 through 6. Their orders are at most 25. The reduction permits arbitrary positive fibre sizes.

To obtain the consequence, add edges until the graph is maximal triangle-free. This preserves the minimum-degree lower bound, and a sparse half in the extension suffices. The Brandt–Thomassé theorem then represents the extension as a proper blow-up of an Andrásfai or Vega graph. The Andrásfai case is covered by Bedenknecht, Mota, Reiher and Schacht. The strict inequality is needed for this invocation of the structure theorem. [Structure theorem and Vega definitions](https://arxiv.org/html/2002.01498v2) · [Sparse halves in Andrásfai graphs](https://arxiv.org/abs/1609.05712)

## Eleven population sizes

Normalize fibre sizes to sum to one. In the notation of Łuczak, Polcyn and Reiher, collect the core vertices into the three consecutive independent colour intervals, and retain separate coordinates for the six crown vertices a,b,c,u,v,w and the two apex vertices x,y. A deleted fibre has mass zero. Write g for these eleven masses and B for the vector with entries 1/9 in the first nine positions and zero in the last two. For each surviving host vertex v put sᵥ = d(v)−1/3, where d(v) is its normalized neighbourhood mass.

The positive regular weights ωᵢ of Fact 4.2 satisfy Aωᵢ = k1 and sum ωᵢ = 3k−1, where A is the host adjacency matrix and k = 9i−6−μ−ν. Thus s ≥ 0 and 3 Σ ωᵢ(v)sᵥ = 1. We use just the rows for the crown, the surviving apices, and two particular core vertices. The core rows are v₀ and v₂ᵢ₋₁ when ν=0, and v₀ and vᵢ₋₁ when ν=1. Each row sees a union of complete groups. Inside the core, v₀ sees the second interval. The other special vertex sees the first interval if ν=0 and the third interval if ν=1. Each sees the crown pair corresponding to its own interval. It follows that every special row has the same incidence on the eleven groups at every index. [Vega construction and regular weights, Section 4.1](https://arxiv.org/html/2002.01498v2)

There are fixed eleven-vectors Cᵥ for these special rows, depending on μ,ν, such that

    g = B + Σ Cᵥ sᵥ.

The checker obtains them at index two and verifies this affine identity on each unit population vector. In detail, let L collect the fibres into groups, let A₂ be the index-two adjacency matrix, and put

    qᵥ = L(ω₂/k₂ + A₂⁻¹ eᵥ / ω₂(v))/3,
    Cᵥ = 3ω₂(v)(qᵥ−B).

All omitted rows have qᵥ = B. The affine test on unit vectors covers every surviving group, and the special-row incidence described above transfers the identity to every index.

For any i ≥ K ≥ 2 the regular weight of a special vertex is at least its value at K. Each crown weight increases by three per index and the other special weights are constant. Hence 3ω_K(v)sᵥ are nonnegative coefficients summing to at most one. We have placed g in the convex hull of B and the finitely many points

    B + Cᵥ/(3ω_K(v)).

This is the step that covers infinitely many indices with a single calculation.

## A bounded set of ordinary populations

Let Tⱼ place mass 1/3 on core group j and each of its two crown partners, and let S put mass 1/6 on each of the six crown groups. Thus B is the mean of the three Tⱼ. The checker verifies directly that the special core points are stars Tⱼ or means of two stars. For μ=1, the surviving apex point is S. For μ=0 the two apex points U,V are signed. Each has three crown entries 1/3 and opposite apex entries ±1/3. Their average is S.

The actual population has nonnegative apex masses. To replace signed points in a convex representation, first match equal quantities of U,V and replace their average by S. If a positive coefficient remains on U, pair it with ordinary points having positive mass in the coordinate where U is negative. There is enough to cancel it, by nonnegativity of that coordinate in the total. Splitting coefficients as necessary, each paired contribution is a multiple of the point on the segment from U to the ordinary point where that coordinate vanishes. The other apex coordinate is nonnegative. The same argument applies when V remains. The stars, B and S have zero apex mass, so only the crown-generated points are needed for these intersections.

The verifier builds the resulting finite collection C of crown-generated populations, their intersections, and B. It enlarges C by permuting the colours and exchanging the crown sides together with their apices. All its elements are normalized and nonnegative. For K=7 there are 37. Every actual g belongs to the convex hull of C, S and the three Tⱼ.

Sort the three coefficients of the Tⱼ in a convex representation. After relabeling the colours they are decreasing. The star contribution is then a nonnegative combination of T₀, (T₀+T₁)/2 and B. Since B belongs to C, the whole population is of the form

    p₀ T₀ + p₁ (T₀+T₁)/2 + p₂ b + p₃ S,

where p is a four-coordinate probability vector and b belongs to the convex hull of C.

## Where triangle-freeness enters

Sample one vertex independently from each of the three core colour groups. At most two of the three pairs can be edges. Therefore some pair of groups has crossing density at most 2/3. An empty group gives a pair with zero crossing cost. For that pair use edge weight 2/3 in the eleven-group graph, and use weight one on all other allowed pairs. There are three choices of the distinguished pair after the colour relabeling. A profile of mass fⱼ selected uniformly fractionally in each group costs at most fᵀAf/2 for this weighted matrix A. This inequality holds for any profile because the designated pair density belongs to the original graph and is fixed.

## Exact certificate and integer halves

The certificate bisects edges of the three-dimensional simplex of p. Replacing either endpoint by the midpoint gives two tetrahedra covering the parent. For each tetrahedron the checker forms all populations obtained by combining one of its four vertices with any b in C. Their convex hull covers the entire cell, since the population formula is affine in each argument separately.

Each leaf gives positive integer weights on vertex-group orderings. For one ordering and each listed population z, fill in order up to mass one half, obtaining f_z. For a general convex combination z = Σ λᵤ u in the cell, interpolate the corresponding fᵤ with these coefficients. The profile fits and its mass is one half. The checker takes the maximum over every pair u,v of fᵤᵀAfᵥ/2 averaged over the listed orderings. This upper-bounds the averaged cost at every z, so some ordering has cost at most that bound. The maximum is strictly below 1/50 on each of the 71 leaves.

Multiply the resulting fractional half on original vertices by the appropriate normalization to obtain vertex selections in [0,1] summing to n/2. Transfer mass between pairs of fractional coordinates. The unordered edge cost along any such transfer is concave, since its quadratic coefficient is minus the edge indicator. One endpoint of the allowed interval has no greater cost and makes another coordinate integral. Round the last fractional coordinate down. This constructs a set of floor(n/2) vertices.

Run `python3 check_vega_tail.py` beside `vega-tail.json` and `check_vega_minimum_degree.py`, with assertions enabled. The check uses only the standard library and exact integers and fractions.
