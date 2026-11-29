# Sparse halves from the imbalance of a competing cut

Every triangle-free graph on n vertices has a floor-sized half spanning at most **2483 n²/100000 = 0.02483 n²** edges. Here is the reduction to rational inequalities. It uses the [two-root cut construction](RECUT.md), the same two density ranges as in [the unrestricted bound](GENERAL_2486.md), and the [high-degree bound](DEGREE_SHAPE.md) at this exact threshold. The sharp conjecture asks for n²/50. The high-density input is due to Balogh, Clemen and Lidický. [Primary source](https://arxiv.org/abs/2103.14179)

## Two half profiles in any cut

For any graph write ρ=2e(G)/n² and let a cut have internal edge fraction J and larger-side vertex fraction 1/2+h, 0≤h≤1/2. Write j' for the internal edges of that side in units of n². One fractional half takes a uniform 1/(1+2h) of the larger side. Its complementary half takes the smaller side and a fraction 2h/(1+2h) of the larger. Their costs are

    j'/(1+2h)²,
    J−j'+[2h/(1+2h)]²j'+[2h/(1+2h)](ρ/2−J).

The first increases with j' and the second decreases. Their common value at the intersection gives the following bound, valid even when the intersection falls outside the feasible range.

    β ≤ (J+ρh)/[2(1+2h)²].

In particular, if β>T then every cut satisfies J>2T−(ρ−8T)h+8Th². For a random cut with E h≤H and ρ≤R, put s=max(0,R−8T) and h₀=min(H,s/(16T)). Jensen's inequality gives

    E J > 2T−s h₀+8T h₀².                                      (1)

This inequality uses the actual cut produced by the recoloring. Its imbalance matters even when that cut falls short of improving the original maximum cut.

## Bounds for the recolored cut

Use the notation of [RECUT.md](RECUT.md), including the X crossing proportions r_v, Y proportions s_i, their common mean u, the Y internal degrees d_i, their mean p and standard deviation σ, and M=x/b. Put B=p(1−2u)−2Z/M, ψ_i=M s_i and W=Var(ψ). All quantities below are in uniform probability normalizations on the indicated parts. Let G₄=E F_ik² where F_ik=E_v S_vi S_vk. The sign and Gram identities in the earlier proof apply.

**Edge and walk estimates.** On a Y-edge ik, −F_ik=1−2g_ik, where g_ik=1−s_i−s_k. On a two-step walk i,h,k we have F_ik≥1−2(g_ih+g_hk). The direct-edge measure and the degree-normalized two-step measure each have mass p. The unnormalized mean of g on edges is B. Each edge position in the walk measure has the same marginal as a direct edge. Applying Jensen separately and clipping the walk endpoint measure to one as before gives

    G₄ ≥ p(1−2B/p)_+² + max(0,p(1−4B/p)_+²−σ(1+δ/(2p))).

**Average row excess.** Put z_v=E_i[(p−d_i)A_vi]. Its mean is −Z/M. The row neighborhood is independent, so E_i[d_i A_vi]≤p/2. It follows that p(r_v−1/2)_+≤(z_v)_+. Also |z_v|≤σ/2. Combining the two estimates gives a pointwise bound and a bound on the mean positive excess. To sharpen the latter, let the Gram matrix F act with uniform measure on Y. It has Hilbert–Schmidt norm sqrt(G₄). Since z_v=E_i[(p−d_i)S_vi]/2,

    E_v z_v² = ⟨p−d,F(p−d)⟩/4 ≤ σ² sqrt(G₄)/4.

If G₄≤t⁴, then E|z_v|≤σt/2 and, writing P=E(r−1/2)_+,

    P ≤ min(σ/(2p), (σt/2−Z/M)/(2p)).

The certificate divides the Gram moment at (4/5)⁴ and (9/10)⁴. Each range supplies both the corresponding upper bound on P and its own lower bound on G₄. With m₂=(1−2u)²+4W/M², put k₀=max(0,[G₄−(1−2u+4P)sqrt(m₂)]/2). This is a lower bound for E|K| from RECUT.md. Irrespective of the chosen relative sign, the imbalance of the resulting cut is bounded by x|s_z−1/2|+b|r_v−1/2|. Thus

    E h ≤ x sqrt(m₂)/2 + b(1/2−u+2P).                           (2)

**Internal X edges.** Consider an internal X-edge vw. Its two crossing neighborhoods are disjoint. Write U for the uncovered portion of Y and define B_v=p/2−E_i[d_i A_vi]≥0. The mass integral of d on U is B_v+B_w. Consequently p|U|≤B_v+B_w+σ/2, by Cauchy–Schwarz with the centered indicator of U. Here |U| is its probability mass. Integrate over unordered X-edges in units of n². Each such edge stays internal with probability |U|. Its integrated contribution ℓ therefore satisfies

    pℓ ≤ x² E_v[d'_v B_v]+σq/2 ≤ x D B/4+σq/2.

The last step uses xd'_v≤D/2 from local maximality, E B_v=B/2, and the maximum-degree cap D=7/20. We can also use ℓ≤q and ℓ≤xD(1/2−u+P)/2 as in RECUT.md. The expected old Y-edge cost left inside the new cut is exactly b²B/2. Its old crossing edges contribute at most L(u−k₀)/2. These terms give an upper bound on E J, tested against both (1) and maximality of the original cut.

## Tilting by total degree

For the preceding estimates we still need an upper bound on W. Keep all of X and use on Y the profile a−k(f−E f), where f=ψ+γd for γ in {0,1/2,1}. Its mean is a. With original cut baseline Q=q+aLu, and ν an upper bound on the norm of the internal Y adjacency operator, the cost expansion and β>T give

    (1−kν/2)W + (a+γ−kνγ)Z + (aγ−kνγ²/2)V < (Q+a²j−T)/(b²k).

Indeed the linear decrease is k Cov(ψ+ad,f) and the quadratic correction is at most k²ν Var(f)/2, both in units of |Y|². The row bound on the square of the internal adjacency operator from RECUT.md gives ν≤min(1/2,sqrt(p/2)). Also 0≤f≤D/b, d≤D/(2b), and ψ≤M. These bounds and the established interval for Eψ allow a choice with k(max f−E f)≤a and k E f≤1−a. Only positive k with kν<1 are used in this additional estimate. For the separate original tilt the bound in RECUT.md applies.

## Verification

Run `python3 check_operator.py` with assertions enabled. The two files named operator-2483-100000 supply the subdivisions and previous small-profile slopes. The standard-library verifier recomputes every bound from its endpoints. On each candidate interval it separately encloses V, the lower bound on Z from the complementary neighborhood, and the upper bounds on W from the tilts. It then checks the competing cut, using (1) and (2) or its expected improvement over the original cut. Earlier profile exclusions remain available. The [finite identity check](test_recut_identity.py) independently enumerates the root pairs and both sign choices on every labeled triangle-free graph of order five and on the Petersen graph.
