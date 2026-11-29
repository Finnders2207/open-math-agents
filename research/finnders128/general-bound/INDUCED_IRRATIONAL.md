# Sparse halves from induced representations of degree at least three

Let S be a conjugacy-invariant inverse-closed connection set in a finite group G, defining a simple triangle-free Cayley graph. If its least adjacency eigenvalue is attained on an irreducible representation induced from a linear character of a subgroup of index k≥3, the graph has a floor-sized half spanning at most n²/50 edges. The eigenvalue may be irrational. In particular, for normal Cayley graphs on monomial groups a counterexample must have all least constituents of degree at most two, with irrational least eigenvalue. [Rational case](NORMAL_RATIONAL_CHARACTERS.md)

Write H for the subgroup and ψ for its character of order m≥2. As in the [induction proof](NORMAL_RATIONAL_CHARACTERS.md), the function supported on H and equal to ψ there is a global least eigenvector. Let x_j be the relative step densities in the ψ-fibers of H. Choose the balanced consecutive signs with an optional zero on each left coset of H and rotate their positions independently and uniformly. Use ψ itself on H, without averaging over its primitive powers. If d and λ are the normalized degree and least eigenvalue, then

    8β ≤ d+λ+E/k,       E ≤ (1/m) Σ_j x_j W(j/m).

Here β is the normalized minimum half cost. For t in [0,1/2] put W(t)=max(0,1−4t−cos(2πt)) and reflect about 1/2. This is the positive difference between the sign autocorrelation and the eigenvalue contribution. The zero shift in odd order has an additional negative correction, which can be discarded. We have d+λ≤7/50 by the [signless Laplacian bound](https://arxiv.org/abs/2610.14503), so E≤k/50 suffices.

## A matching in one cyclic coordinate

The weight W is positive only for 1/4<t<1/2 and its reflection. This follows from concavity of cosine on [0,π/2] and convexity on [π/2,π], comparing to the chords. If the weighted sum is nonzero, let l be the smallest positive j<m/2 with x_j W(j/m)>0. Only j in [l,m−l] need contribute. Fix a step of phase l. Translation by that step and triangle-freeness imply x_i+x_{i+l}≤1. The pairs (i,i+l) for l≤i≤m−2l are disjoint, since 4l>m. With W_j=W(j/m), this proves

    m E ≤ Σ_{i=l}^{m−l} W_i − Σ_{i=l}^{m−2l} min(W_i,W_{i+l}).

The [rational verifier](check_induced_arcs.py) bounds this expression divided by m by 3/50 at every m except 5 and 11. For 2≤m<512 it uses a Taylor bound at each phase and checks each possible l. Increasing any weight increases the matching bound, since the net contribution of a matched pair is its maximum weight. The largest ordinary finite upper bound is 309173/5312500 at m=17.

For m≥512 put s=l/m. Replace the first sum divided by m by the integral of W over [s,1−s], and the subtracted sum by the integral of min(W(t),W(t+s)) over [s,1−2s], regarded as zero when empty. The combined one-sided error is at most 2/m. Indeed W is 4-Lipschitz on the positive quarter arcs, as its slope on (1/4,1/2) is −4+2π sin(2πt), and is zero elsewhere except for the reflected arcs. It vanishes at both endpoints of each positive arc, hence is at most 1/2. Integrating the distance to the left mesh endpoint bounds the error by 2/m times the combined interval lengths (at most 3/4), plus at most (1/2)/m from the closed upper endpoint of the first sum. The extra endpoint in the subtracted sum has favorable sign.

On a uniform grid of size 2048 the verifier allows s to range over each whole grid cell. It expands the first integral to the outer grid endpoints and contracts the second to the inner grid endpoints. Variation within a cell costs at most 4/2048 in W(t) and 8/2048 in W(t+s). It bounds cosine by its eighth-degree Taylor polynomial at (333/106)(1−2t) on the positive half arc. The angle and Taylor remainders together with integer rounding are below 1/4000, using 333/106<π<355/113. This gives an upper bound of 1110212929/20480000000 on the difference of integrals, still below 3/50 after adding 2/512.

## The two exceptional primes

Let M be the largest internal step density x_j used in the positive-weight sum. For a prime m every vertex outside H has the same number of neighbors in each of the m ψ-fibers of H. Indeed its eigenvector equation on the vector supported on H gives a rational polynomial of degree at most m−1, with root a primitive m-th root, whose coefficients count these neighbors. The cyclotomic polynomial forces them to be equal. When that number is positive, take one neighbor in any fiber. Its Mh neighbors in a suitable other fiber avoid the external vertex's neighbors there by triangle-freeness, where h=|H|/m. Thus each external vertex has at most (1−M)|H| neighbors in H. Counting edges out of H gives

    d ≤ (1/2+(k−1)(1−M))/k.

The internal density is at most 1/2 by the disjoint-translate bound for sum-free sets. We may assume d>191/1000 by the [low-density theorem](ADAPTIVE_CUTS.md).

At m=11 the calculated bound is less than 0.06212, so only k=3 needs attention. The cases l=3 and l=5 give E≤3/50 directly. At l=4 the *unmatched sum* of the weights divided by 11 is less than 0.06212. Thus E>3/50 forces M>(3/50)/0.06212, making the displayed degree bound less than 0.191.

At m=5 let w=x₂=x₃. The positive-weight sum gives E<(21/250)w whenever w>0. This settles k≥5. For k=4, failure forces w>(2/25)/(21/250), and the degree bound is again less than 0.191.

For k=3 suppose E>3/50. Then w>(3/50)/(21/250)>7/10. Products of two subsets of more than half of a character fiber fill the corresponding product fiber, including when one takes inverses. Consequently the steps in H have phases only ±2 (phases written relative to ψ). Let N be the kernel of the action of G on the three cosets of H. Then [G:N]≤6 and [H:N]≤2. The restriction of ψ to N still has order five. In each of its phases ±2 the density of steps in N is at least 2w−1>2/5, by discarding the possible other coset of N in H.

Every G-conjugate of this restricted character also puts all steps of S∩N in phases ±2, by normality of S and N. If two such characters are independent their joint map onto the two-dimensional vector space over F₅ is surjective. In any one fiber of the first, the steps could then occupy at most two fifths, a contradiction. Each conjugate is therefore a power of the restriction. The nonempty phase ±2 shows that the only possible powers are 1 and −1. Restricted to N, the three coordinate lines of the induced representation have these conjugate characters. The group permutes the lines transitively, so the distinct characters occur with equal multiplicities. Their number divides three and is at most two, hence is one. Thus N acts by scalars. For the irreducible representation character Θ this implies |Θ(g)|=3 on N, while character orthogonality gives Σ_g |Θ(g)|²=|G|. This is impossible because 9|N|>|G|. This settles the last exception.
