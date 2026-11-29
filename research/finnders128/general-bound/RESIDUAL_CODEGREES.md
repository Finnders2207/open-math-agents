# Improving a sparse half by comparing two neighborhoods

Let β be the minimum fractional half cost of a triangle-free graph, with vertex and edge masses measured in units of n and n². A fractional half is a function to [0,1] of mean 1/2. Rounding along two fractional coordinates preserves the mass until at most one fraction remains, and can only decrease the edge cost since it is concave along the transfer. Dropping the remaining fraction proves the floor-sized version.

## An inequality for every triangle-free graph

Take disjoint independent sets A and B of masses a,b<1/2, and let R be the remaining vertices, of mass r. Write ρ=2e/n² and j=e(A,B)/n². Use d_U(v)=|N(v)∩U|/n, with the original n in the denominator. With p=(1/2−a)/r, define on R

    z(v)=(1−p)d_A(v)−p d_B(v),       f(v)=z(v)−mean_R z.

Write V=∫_R f², with integral taken under the original uniform vertex measure, and D=max_R d_R. For every λ≥0 with λ max_R|f|≤min(p,1−p),

    β ≤ p(1−p)(ρ/2−j) − (λ−λ²D/2)V.                     (1)

In particular, whenever f is nonzero, a sufficiently small positive λ gives a strict gain. The baseline is the two-neighborhood argument in Razborov's Proposition 1.1. [Razborov](https://arxiv.org/abs/2104.09406)

For the first half take A and use profile p−λf on R. For the other take B and the complementary profile on R. Both halves have the right mass because ∫_R f=0. Mix them with weights 1−p and p. At λ=0 the cost is p(1−p)(ρ/2−j). The changes linear in λ from edges within R cancel in this mixture. The external linear change is −λ∫_R fz=−λV. The quadratic change is λ²⟨f,H_R f⟩/2, where H_R is adjacency integrated on R with the original measure. The inequality 2f(v)f(w)≤f(v)²+f(w)² on every edge gives ⟨f,H_R f⟩≤DV. This proves (1).

## A regular graph and its short walks

Suppose all normalized degrees equal d>0. For an oriented edge xy take A=N(x), B=N(y); these are disjoint. If d≥1/2 a neighborhood already gives an independent half, so suppose d<1/2. Both masses are d and p=1/2. Define c(u,v)=|N(u)∩N(v)|/n and b(v)=c(x,v)−c(y,v) on R. Then ∫_R b=0, because the edge masses from A and B into R are both d²−j. For any t≥0 satisfying t max_R|b|≤1, take the signed profile +1 on A, −1 on B, and −t b on R. The corresponding half selects (1+sign)/2 at each vertex. Its exact cost is

    d/8 − j/4 − (2tG−t²Q)/8,
    G=∫_R b²,      Q=⟨b,H_R b⟩.                             (2)

Regularity makes both complementary halves have the same cost. Since |b|≤d and Q≤dG, the choice t=1/d always gives β≤d/8−j/4−G/(8d). Larger feasible t are sometimes better.

For a finite graph F let t(F) denote its labeled homomorphism density obtained by independent uniform sampling, with all edges of F required. Write C₄=t(Cycle₄), C₅=t(Cycle₅), and K=t(K₂,₃). Averaging (2) gives

    8β ≤ d − 4C₄/d + 2(C₅+K)/d².                             (3)

Indeed the oriented-edge mean of j is C₄/d. Before restricting to R, the edge mean of ∫(c(x,v)−c(y,v))² is 2C₄−2C₅/d. On N(x) the first codegree is zero. The contribution of c(y,v)² there averages to K/d: integrating the common root x of y and v leaves the third power of c(y,v). Removing the two disjoint neighborhoods therefore leaves E_edge G=2[C₄−(C₅+K)/d]. In particular (3) improves the bound d/8−C₄/(4d) by exactly E_edge G/(8d) in its right-hand side. The conventions here count a single labeled cycle; Razborov's induced C₄ convention counts three labelings.

## When the correction vanishes

Fix v and set U_v=V(G) outside v and N(v). The correction vanishes on average exactly when c(v,·) is constant on each connected component of G[U_v], for every v. This follows by writing the correction as the sum of squared differences along all edges in those induced graphs. The omitted vertex v itself is isolated outside N(v). When each U_v is connected and nonempty, its mean codegree equals (d²−d/n)/(1−d−1/n), independent of v. Thus in this family the correction vanishes exactly when every pair of distinct nonneighbors has the same number of common neighbors. This is the strongly regular case, which Razborov settled for the sharp n²/50 target. [Razborov, Theorem 3.5](https://arxiv.org/abs/2104.09406)

More quantitatively, suppose the combinatorial Laplacian of every G[U_v], divided by n, has spectral gap at least η, meaning

    (1/2)∫_{U_v²} H(x,y)(g(x)−g(y))² ≥ η ∫_{U_v}(g−mean_{U_v}g)².

Applying this to g=c(v,·) gives a gain of at least ηV₀/(4d²) over d/8−C₄/(4d), where

    V₀ = C₄−d²/n−(d²−d/n)²/(1−d−1/n).

Here d²/n removes the diagonal pairs and the final term subtracts the squared mean on the nonneighbors.

## Example

On the cyclic group of order 12 join vertices differing by ±2 or ±3. For the root edge 0,3 the uniform remainder half has cost 7/2 edges, above 12²/50. Assigning the four remaining vertices using (2) with t=12 produces a six-vertex set with two edges. The proportions and the bound carry over to every uniform blow-up. The [exact checker](check_residual_codegrees.py) verifies the counts, walk identity and local cost expansion directly.
