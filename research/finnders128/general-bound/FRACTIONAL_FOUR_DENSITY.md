# Sparse halves through density 0.204 with a fractional four-coloring

Let G be a triangle-free graph of fractional chromatic number at most four and ordered density ρ=2e(G)/n² at most 51/250. Then there is a set of floor(n/2) vertices spanning at most (1/50−1/500000)n² edges. In particular the usual n²/50 target still holds after adding up to n²/500000 arbitrary edges to G. The [two-independent-set argument](FRACTIONAL_COLOR_HALVES.md) reached density 1/5. An ordinary four-coloring has a separate [density bound of 0.22](FOUR_COLOR_HALVES.md).

Normalize vertex mass to one and unordered edge costs by n². Set T=1/50−1/500000, U=51/250 and E₀=U/2. Write E=ρ/2 for the true edge mass. Suppose every fractional half costs more than T. A half is a profile taking values in [0,1] with total mass 1/2. On finding one of cost at most T, transfer mass between fractional coordinates. Edge cost is concave in a transfer between two coordinates, so one can move to an endpoint without increasing it. Drop any final fractional vertex. Independent twins may be split and their selections averaged back, preserving the mass and every edge product between original vertex classes.

## A fixed-mass sample inside any induced subgraph

In local units let H be an induced subgraph, possibly with vertex weights, of ordered density d. For any integer k≥2 partition it into k equal parts with sum of internal edge costs at most C/(2k²), where C=7/10. Peel independent parts of mass 1/k until this is impossible. Fractional four-colorability provides a random independent set containing each vertex with probability 1/4, obtained by sampling a fractional color and thinning if necessary. Applying it to the remainder shows that the largest independent set has at least a quarter of the remaining mass. Consequently fewer than four parts remain to be filled. If one remains, the triangle-free edge bound gives cost at most 1/(4k²). Indeed for each edge the degrees of its endpoints sum to at most the total vertex mass, which gives the bound by averaging and Cauchy–Schwarz.

If m=2 or 3 parts remain, normalize their total mass to one. Every degree is at most D=1/m since neighborhoods are independent. Write d₀ for the mean degree, q=md₀, and e₀=d₀/2. For a vertex y of degree w let L be the integral of the degrees of its neighbors. The mean of L is the second moment of degrees, so there exists a y with

    L−e₀w ≥ d₀²/2,       w ≥ w₀=q²/[m(2−q)].

The second inequality uses L≤Dw. Give the first remaining part the profile D+f with f=(1−D)(1_N(y)−w)/(1−w). This takes all neighbors of y and uniformly fills the missing mass. Distribute the rest equally among the other m−1 parts. For the unordered edge quadratic form Q, the total cost is d₀/(2m)+Q(f)/(1−D) by expansion. Since the neighborhood is independent, Q(1_N(y)−w)=−w(L−e₀w). Rescaling to the original remainder mass m/k gives an upper bound, in units of 1/(2k²), of

    q − (1−1/m) w₀ q²/(1−w₀)² ≤ 7/10       (0≤q≤1, m=2,3).

The checker bounds this expression on each of 1,000 intervals by evaluating the leading q at the upper endpoint and the nondecreasing subtracted term at the lower. The maximum certified upper bound is less than 0.692. This proves the partition estimate, including the case of a zero-edge remainder.

For any z∈[0,1], select floor(kz) parts, the fraction {kz} of one further part if needed and none of the others, permuting the selections uniformly. The mass is exactly z and each vertex has marginal z. Write

    v_k(z)=z(1−z)−{kz}(1−{kz})/k,        g_k(d)=(d−C/k)/(k−1).

Selections of distinct parts have covariance −v_k(z)/(k−1). Summing over edges gives an expected saving of at least v_k(z)g_k(d)/2 compared with uniform selection. For a subgraph of mass r in the original graph multiply the saving by r². The complement gives the same saving. The uniform profile is always available.

## Every induced bipartite set

Let S be such a set, of mass m and internal edge mass j. Its complement R has mass r=1−m and internal edge mass h. We prove the single strict inequality

    j > U/16 + (11/100)(m−7/16).                            (1)

First suppose m≤1/2. Put c=1/(2r). Uniformly taking c of R gives h c²>T, so d=2h/r²>8T. Replace that profile with the fixed-mass sample just constructed. Its expected cost and that of the complementary half each improve by at least G=r²v_k(c)g_k(8T)/2 for any k with g_k(8T)≥0. Mix the first and second half with weights 1−c and c. The original mixture costs c²j+c(1−c)E. Therefore

    j > 4T r² − (1−2m)E₀ + 2r⁴ v_k(c)g_k(8T).

We may also drop the gain. The checker verifies (1) on [0,1/2] using these bounds and k from 6 to 16. On each closed interval it minimizes the quadratic part minus the line exactly. It bounds r⁴ and c(1−c) from below and bounds the rounding product from above using the maximum distance to a fixed nearest integer at the midpoint, capped at 1/2. The interval width is 1/10000. Even the smallest certified margin exceeds 0.000001.

For m>1/2 every independent set has mass less than half, so each shore of S is large enough to omit m−1/2 from it. Choose the shore to reduce with probability proportional to its mass and remove the required mass uniformly within that shore. Each edge has expected retained product (1−m)/m. Thus j>Tm/r. Applying the preceding complementary uniform trials to the smaller set R gives h>4Tm²−(2m−1)E₀.

There is also a cap on j. Take one shore of S in full, avoid the other, and fill fraction z of R to reach a half. Both shores are smaller than half, so 0<z<1. Mix this half and its complement with probabilities 1−z and z. The expected cost before the fixed-mass replacement is p(E−j), where p=z(1−z). Set k=8 and t=C/k. If d=2h/r²≥t, replacing the selections on R gives

    E−j > T/p + r²g_k(d)[1−1/(4kp)]/2
        ≥ 4T + r²(d−t)/(2k).

The last step uses p≤1/4 and T>r²g_k(d)/(8k). Indeed d≤1 and T>1/[8k(k−1)]. If d<t the uniform trial gives the same final inequality. Substituting the lower bound on h gives

    j < cap(m) = E₀−4T − [8Tm²−2(2m−1)E₀−(1−m)²t]/(2k).

For m≥1/2, the derivative of Tm/(1−m)−cap(m) is at least 4T−2E₀/k>0. The difference is already positive at m=513/1000, so larger values are impossible. Up to that endpoint the derivative of Tm/(1−m) is smaller than 11/100. Checking its value against (1) at the endpoint therefore suffices. The margin exceeds 0.000010. This settles all masses.

## Two independent draws finish the proof

Independently draw two independent sets from the fractional coloring with every vertex marginal exactly 1/4. Take their union for S. The union induces a bipartite graph because intersection vertices have no neighbors in either set. A vertex lies in the union with probability 7/16. An edge is covered exactly when its endpoints occur in different draws, which has probability 1/8. Averaging (1) thus gives E/8>U/16, contradicting E≤U/2.

All scalar checks use the Python standard library and exact rational arithmetic. From the download directory run `python3 check_fractional_four_density.py`. [Checker](check_fractional_four_density.py)
