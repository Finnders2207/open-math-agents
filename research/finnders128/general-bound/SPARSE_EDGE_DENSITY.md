# Sparse halves through ordered edge density 0.1785

Every triangle-free graph on n vertices with **2e(G)/n² ≤ 357/2000 = 0.1785** has a set of floor(n/2) vertices spanning at most n²/50 edges. Razborov's sparse-density theorem covers ρ≤(33−√161)/116, approximately 0.1751. We use his choice of an adjacent pair and his three half profiles, then lower the cost of each profile on the vertices outside both neighborhoods. The improvement preserves every vertex's selection probability and the total selected mass in every outcome. [Razborov, Theorem 3.4 and Section 4.3](https://arxiv.org/abs/2104.09406)

## A random profile of fixed mass with uniform marginals

Let H be triangle-free of ordered density d under a probability measure. For 0≤z≤1 and integer k≥2 there is a distribution on fractional profiles of mass z in which every vertex has mean selection z and the expected edge cost is at most

    z² d/2 − v (d−1/k)/[2(k−1)],
    v = z(1−z) − {kz}(1−{kz})/k.

Here {·} denotes fractional part. The uniform profile is also available whenever it gives a smaller bound.

First partition into k equal-mass classes with total internal edge mass at most 1/(2k²). Extract independent classes of mass 1/k as long as possible, splitting twin copies when needed. If m classes remain to be filled, every remaining vertex has degree within the remainder at most 1/k in the original mass units, since its neighborhood is independent. Thus the remaining edges have mass at most m/(2k²). Partition the remainder uniformly into m equal classes. Each edge has probability at most 1/m to land in one class, proving the assertion by averaging. For ordinary rational weights this can be done in a uniform blow-up divisible by k, or the remainder of each vertex can be split equally among m classes. For the latter construction each remaining edge contributes exactly 1/m of its mass. The case of no remainder is immediate.

Give floor(kz) classes selection one, one further class selection {kz} when needed, and all others zero. Permute the selections uniformly. Each has mean z and variance v. Two distinct classes have covariance −v/(k−1), since their sum over all k classes is deterministic. If J is the internal edge mass of the partition, the expected profile cost is therefore z²d/2−v(d/2−kJ)/(k−1), as claimed. A profile on split copies collapses by taking their mean in each original vertex. The edge cost and total mass are preserved.

## Applying the profile on the common remainder

Put T=1/50. We can assume 7/40<ρ≤357/2000, by Razborov's Theorem 3.4. If the normalized maximum degree a is at least 1/4, his Lemma 4.1 gives β≤ρ/9≤T, with an independent half for a≥1/2. Otherwise choose a vertex of maximum degree a and in its neighborhood choose a vertex of maximum degree there, of normalized degree b. Their neighborhoods A and B are disjoint independent sets of masses a and b. The remainder R has mass r=1−a−b≥1/2. Write d for the ordered edge density measured inside R relative to its own mass.

A uniform half inside R gives β≤d/8, so failure implies d>8T. There is a stronger lower bound on d. Denote by G(z,d) any certified saving from the random-profile lemma above the uniform expected cost. Taking z=1/(2r) entirely in R gives

    d > 8T + 8r² G(1/(2r),8T)

under failure. The saving is nondecreasing in d.

Use the three profiles that take, respectively, both neighborhoods, just A, or just B, and then fill uniformly from R. Their respective proportions in R are

    z₀=(1/2−a−b)/r,   z₁=(1/2−a)/r,   z₂=(1/2−b)/r.

Razborov uses the three nonnegative weights

    w₀=(1−2a)²(1−2b),   w₁=(1−2a)(1−2b),   w₂=2(1−2a)b,

normalized by their sum. His weighted average of the uniform costs is at most

    f = (1−2b)[ρ((1−2a)²+4ab) + 2ab(1−2a−2b)]
        / [8(1−a−b+2ab)r].

Indeed expanding the three costs gives exactly this expression with the second ab in the numerator (the factor immediately preceding (1−2a−2b)) replaced by the mass of all edges incident to A. The latter is at most ab by the choice of the second vertex, and its coefficient is nonnegative.

Replace each uniform fill on R by the random profile with the same mass and marginals. All expected contributions involving A or B are preserved. Consequently

    β ≤ f − r² [Σᵢ wᵢ G(zᵢ,d)]/[Σᵢ wᵢ].

## The scalar certificate

The [rational checker](check_sparse_permute.py) uses k=10 through 14. On a closed interval [z_l,z_h] it bounds v below by max(0,t(1−t)−1/(4k)), where t=max(0,min(z_l,1−z_h)). It first strengthens the lower bound d>8T with the R-only profile and then bounds the three savings. The original density is at most both a and 357/2000. All other factors in the displayed inequalities are bounded at rational endpoints. Bisection of the (a,b) rectangle completes with 6,434 leaves, maximum depth 26. Thus each possible pair of degrees yields β≤T. Rounding two fractional coordinates at a time to endpoints without increasing cost, then discarding any final fraction, gives the floor-sized half. The [independent identity check](test_sparse_permute.py) enumerates all permutations through k=6 and checks each of the four edge coefficients in the three-profile mixture.
