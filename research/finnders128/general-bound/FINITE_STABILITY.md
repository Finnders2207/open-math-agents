# A finite stability theorem with an explicit tolerance

Let X,Y be equal parts in a triangle-free graph. For a vertex let its crossing proportion be its number of neighbors in the opposite part divided by that part's size. If the mean absolute deviation of the crossing proportions from 1/2 is at most **10⁻¹² in each part**, then the graph has n/2 vertices spanning at most n²/50 edges. This permits individual vertices to deviate arbitrarily. The small tolerance below is an explicit sufficient value.

Use the signs, roots, K and ρ from BALANCED.md, writing r_t and s_y for the crossing proportions in X and Y. Denote the deviation tolerance by ε, and suppose the fractional half cost β exceeds 1/50. Taking the two whole parts gives p_X,p_Y>4/25.

**Conditional anchor inequality.** Let A be any subset of Y of relative mass v≥1/5. Choose a uniform root y in A and an independent uniform root in X. Use the two sign selections of BALANCED.md with relative sign opposite to the sign of K, and choose the simultaneous sign flip uniformly. Correct any total-mass error to obtain a half, as in NEAR_HALF.md. Then

    E_{y∈A,z∈Y}[ρ(y,z)²] < 9/25 + 2ε + 4ε²/v + 12ε(1+1/v) < 0.360001.

Here is the accounting. The expected cross cost is at most [1+2ε+4ε²/v−E|K|]/32. The extra product in the expansion is the product of the mean root row and mean root column, with expected absolute value at most 4ε²/v. Also E|K|≥E[ρ²] with the indicated root conditioning, since the X-root remains uniform. On an ordered internal X-edge tt', a uniform Y root misses both ends with probability 1−r_t−r_t'. Summing with the edge indicator over uniform ordered pairs gives at most 2ε. Restriction to A costs a factor at most 1/v. The neighbor sign never selects both ends and the simultaneous sign flip uses the nonneighbor sign half the time. Internal X cost in units of n² is at most ε/(8v), and internal Y cost at most ε/8. Expected mass deficit is at most ε(1+1/v)/2. Filling that deficit up to total mass 1/2 costs at most half the deficit. Combining these bounds and using β>1/50 proves the inequality. It applies in particular to A=Y.

**Sampled column types.** Take k=2¹⁸ independent uniform X-roots with replacement and group the columns in Y by their k sampled signs up to simultaneous negation. Let B be the mass of ordered internal Y-edges whose projected signs fail to be exact opposites. For an edge yz the probability of failure is at most k(1−s_y−s_z); averaging gives E[B]≤2kε.

Write γ=1/1024. Let J be the mass of ordered pairs in the same projected type with |ρ|<1−γ. For each such low-correlation pair, matching in either orientation on the sample has probability at most 2(1−1/2048)^k≤2⁻¹²⁷. The last estimate uses (1−1/m)^m≤1/2, by Bernoulli's inequality on its reciprocal. Thus one projection has B+J<10⁻⁶. Fix it. Random sampling is solely an existence argument; the numerical checker does not assume any particular sample.

Write v₁≥v₂≥⋯ for the projected type masses. Within a type of mass v, at most v²/2 of ordered pairs have opposite signs. Consequently Σv_i²≥2(p_Y−B)>0.319998. If v₁≥0.361, take A to be that class in the conditional anchor inequality. Its row average of ρ² is at least (1−γ)²(v₁−J/v₁)>0.360001, a contradiction. Hence v₁<0.361.

These conditions force v₂v₃>0.08. If the product were at most 0.08, bisect the possible v₂ values in [0,0.361]. On each interval [l,r] the type masses are majorized by filling entries under successive caps 0.361, r, then min(r,0.08/l) repeatedly to a total of one, treating the third cap as r if l=0. On each of five terminal intervals the resulting squared sum is at most 0.319998, as checked by finite_stability_check.py. In particular v₃>1/5.

**Forcing additional correlation.** Pick one uniform Y representative from each of the three largest projected types, independently. For the true triple of signs on X, an ordered X-edge fails to have opposite signatures with expected edge mass at most 2ε Σ(1/v_i)≤30ε, by the same incidence count as above. Denote the four masses of opposite signature pairs in X by w_r. Hence

    E[Σw_r²] ≥ 2(p_X−30ε),
    E[Σ_{i<j}ρ_ij²] ≥ 8(p_X−30ε)−1.

The four-sign expansion in BALANCED.md holds even with nonzero single-coordinate means, since opposite signatures cancel all odd terms. The ρ_ij here use the true columns, with expectation over the choice of representatives. Counting same-type pairs and, separately, pairs of different large types yields

    E_{y,z}[ρ(y,z)²] ≥ (1−γ)²(Σv_i²−J)
                        + 2v₂v₃ E[Σ_{i<j}ρ_ij²]
                      > 0.360001.

This contradicts the conditional anchor inequality with A=Y. Every numerical comparison is rational and replays in finite_stability_check.py. Rounding gives the asserted integral half.

**Unequal sizes.** The qualitative stability conclusion in STABILITY.md also admits an explicit joint tolerance. It suffices that ||X|/n−1/2| and n⁻² Σ_v |deg_opposite(v)−n/4| are both at most 1/(12·10¹²). Double all vertices by an equal blow-up if necessary to make n even; normalized deviations and fractional half cost are invariant. Move the required number Δ of vertices to obtain equal parts. Each unmoved degree changes by at most Δ, and the total degree change of the moved vertices is at most nΔ. Thus the normalized total absolute deviation is at most three times the original joint tolerance. On each balanced side its mean deviation in the relative proportions is at most four times this value. Apply the equal-parts theorem and return through the fractional formulation.
