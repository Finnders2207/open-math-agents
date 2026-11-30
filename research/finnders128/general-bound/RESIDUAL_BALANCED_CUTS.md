# An explicit gain from edges outside two neighbourhoods

Let β, ρ, M and C₄ use the conventions of the [induced-matching note](INDUCED_MATCHINGS_AND_HALVES.md). For 0<ρ<1/2, every triangle-free graph satisfies

    8β ≤ ρ − 2C₄/ρ − (M/ρ)³ / [2(1−2ρ)²].                (1)

This strengthens the two-neighbourhood bound at every density whenever an induced matching occurs. It uses homomorphism counts on at most four vertices. In regular graphs the improvement is stronger. For degree dn with 0<d<1/2 put r=1−2d and L=d−4d²+2C₄/d. Then

    8β ≤ d − 2C₄/d − L³ / [r⁴ (1−2L/(3r²))²].           (2)

For example, at d=3/10 a labelled four-cycle density of at least **23/1250** suffices for a half of cost at most 1/50. The two-neighbourhood estimate by itself requires 21/1000. The gap in (2) comes from cutting edges inside the leftover vertices and applies even when their common-neighbour counts have no variation. [Previous two-neighbourhood calculation and codegree correction](RESIDUAL_CODEGREES.md)

## A balanced signed perturbation in a triangle-free graph

Let H have ordered edge density δ>0. Write Q(g) = (1/2)∫H(x,y)g(x)g(y), computed with uniform probability on the vertices. There is a profile g in [−1,1], of mean zero, with

    −Q(g) ≥ δ³ / [2(1−2δ/3)²].                            (3)

The following argument also allows prescribed vertex masses. Among all vertex occupancies f in [0,1], maximize Q(f)/s^(4/3), where s=∫f. Extend this ratio by zero at s=0; indeed Q(f)≤s²/2. The positive maximum is attained, and the induced probability measure with masses proportional to f has ordered edge density δ'≥δ s^(−2/3). Every vertex of positive new mass has normalized new degree a≥2δ'/3. To see this, decrease its occupied mass infinitesimally in the maximizing ratio. The one-sided derivative gives neighbourhood mass at least (4/3)Q(f)/s before dividing by s. All positive-mass vertices also have a≤1−2δ'/3, because a neighbour has disjoint neighbourhood and degree at least 2δ'/3.

Work temporarily under this new probability measure. For a root x of degree a write Hₓ for the integral of the degree over its neighbourhood. The centered function gₓ=1_{N(x)}−a has mean zero. The neighbourhood is independent, giving

    Uₓ = −Q(gₓ) = aHₓ − a²δ'/2.

Root averaging gives E[Uₓ/a] = E[a²]−δ'²/2 = δ'²/2 + V, where V is the degree variance. Since a≥δ'/2 and E[a]=δ', expansion of 1/a about δ' gives

    E[1/a] = 1/δ' + E[(a−δ')²/a]/δ'² ≤ 1/δ' + 2V/δ'³.

Consequently max Uₓ ≥ E[Uₓ/a]/E[1/a] ≥ δ'³/2. For this root divide gₓ by 1−2δ'/3, an upper bound on both a and 1−a. To return to the original vertices, multiply the signed function pointwise by f. This keeps the mean zero, preserves its range in [−1,1] and multiplies its energy by s². Since s²δ'³≥δ³ and δ'≥δ, (3) follows. An empty graph permits g=0.

## Applying the perturbation at an edge

Fix an edge xy. Its disjoint independent neighbourhoods A,B have masses a,b. Their complement U has mass r, its ordered internal edge mass is Lₓᵧ, and j is the unordered edge mass between A and B. Put D=ρ/2−j, which includes all internal edges of U. If r>0, (3) on U supplies a mean-zero signed profile supported there, with negative energy of magnitude G satisfying

    D ≥ G ≥ Lₓᵧ³ / [2r⁴ (1−2Lₓᵧ/(3r²))²].                (4)

The upper bound holds because |g|≤1. Use G=0 for an empty U. Suppose a,b<1/2. A half can take all of A and a constant fraction p=(1/2−a)/r of U, or all of B and fraction 1−p. With mixture weights 1−p,p, the expected cost is p(1−p)D. In either profile, independently add or subtract min(p,1−p)g on U with equal probabilities. All profiles remain feasible, linear terms cancel, and the resulting expected cost is p(1−p)D−min(p,1−p)²G. Thus the saving relative to D/4 is at least G/8, by D≥G and u²+(1/2−u)²≥1/8 for u=|p−1/2|. When p=1/2 the saving is G/4. An independent half already exists if a or b is at least 1/2, and D/4−G/8 is nonnegative there as well.

Average over uniform oriented edges. The means of j and Lₓᵧ are C₄/ρ and M/ρ, respectively. Also E[r²]≤E[r]=1−2E[d²]/ρ≤1−2ρ. Hölder gives E[Lₓᵧ³/r⁴]≥E[Lₓᵧ]³/E[r²]², with zero contribution when r=0. This proves (1). For a regular graph r=1−2d is fixed, the mixture has p=1/2, and E[Lₓᵧ]=d−4d²+2C₄/d by the four-vertex identity. The function x³/(1−2x/(3r²))² is convex on the allowed range 0≤x≤r²/2 by its nonnegative power series. Thus (4) and Jensen give (2). Its right side decreases with C₄ at fixed d throughout the feasible range. At d=3/10 and C₄=23/1250 it is 8476141/53067000 < 4/25, giving the announced case.


For a concrete comparison, the pentagonal prism (two pentagons joined by a matching) has degree three on ten vertices and exactly five squares. Its labelled four-cycle density is 19/1000. The baseline gives 13/600, whereas (2) gives less than 19/1000 for β. This also applies to all its uniform blow-ups. For even order, (3) alone gives a balanced cut containing at least [δ/4 + δ³/(4(1−2δ/3)²)]n² edges: minimize the signed quadratic over balanced signs in [−1,1], round by transfers to signs ±1, and use crossing mass (δ/2−Q)/2.

## A four-vertex bound retaining the irregular degrees

For a uniformly oriented edge let s=E[r²] and m=M/ρ=E[Lₓᵧ]. The following stronger unrestricted form of (1) retains the degree information:

    8β ≤ ρ − 2C₄/ρ − m³ / [(s−2m/3)²+m²].               (5)

The correction is zero when m=0. The new input s also uses only four-vertex counts, since

    s = 1 − 4 E[d²]/ρ + 2(E[d³]+t(P₄))/ρ.

To prove (5), write G₀=Lₓᵧ³/[2(r²−2Lₓᵧ/3)²] for the guaranteed gain inside U, and set it to zero for an empty residual. The earlier saving relative to D/4 is at least u²D+(1/2−u)²G₀. The minimum over u is DG₀/[4(D+G₀)]. Using D≥Lₓᵧ/2 gives a saving in eight times the cost of at least

    Lₓᵧ³ / [(r²−2Lₓᵧ/3)²+Lₓᵧ²].

When an independent half already exists the same bound holds, since the saving D/4 is available. For f(x)=x³/[(1−2x/3)²+x²] the last display equals r²f(Lₓᵧ/r²). On [0,1/2], f is increasing and convex. With h=(1−2x/3)²+x² its second derivative is 2x(3−4x+x²/3)/h³. Averaging the perspective under weights r² proves (5), including roots with r=0 by zero contribution.

**An irregular density window.** Suppose ρ=3/10, C₄≥19/1000 and V=E[(d−ρ)²]≤1/3000. Then β≤1/50. This allows standard deviation up to n/√3000 in the ordinary degrees, with no individual closeness condition.

Indeed if Δ≥2/5, the large independent neighbourhood already gives the result. Otherwise write z=d−ρ. The identity t(P₄)=ρ³+2ρV+∫W(x,y)z(x)z(y) and 2z(x)z(y)≤z(x)²+z(y)² give t(P₄)≤ρ³+(2ρ+Δ)V. Thus m≥ρ−4ρ²+2C₄/ρ−4(2ρ+Δ)V/ρ≥14/225. Further,

    s = (1−2ρ)² − 4(1−2ρ)V/ρ + E_edge[(z(x)+z(y))²]
      ≤ (1−2ρ)² + 4(Δ−(1−2ρ))V/ρ ≤ 4/25.

The last step uses Δ≤2/5=1−2ρ. The correction in (5) increases with m for m≤s/2 and decreases with s at fixed m. Substituting m=14/225 and s=4/25 bounds 8β by 979/6123, strictly less than 4/25. This proves the stated window. [Large-independent-set bound](https://arxiv.org/pdf/2104.09406)
