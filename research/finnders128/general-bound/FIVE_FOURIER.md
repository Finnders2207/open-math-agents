# Five-phase Fourier moments extend the order-five result to density 0.23

Every finite triangle-free abelian Cayley graph with a least character of order five satisfies the sparse-half bound at ordered edge density at most 23/100. Thus for the groups F₅ᵏ only the interval (0.23,0.24] remains, by the [dense case and half constructions](FIVE_CHARACTER.md).

## A five-phase inequality

Put ζ=exp(2πi/5). For arbitrary complex numbers v,z define s_j=2 Re(ζʲv+ζ²ʲz). Then

    (min_j s_j)(|v|²+|z|²)/2 ≤ (14/5) Re(vz²) + Re(v² conjugate(z)).

The zero case is immediate. Otherwise L=−min_j s_j is positive, since the s_j sum to zero and Fourier inversion recovers v,z. Put p_j=(1+s_j/L)/5, so the five entries are nonnegative, sum to one, and one of them is zero. Rotate that zero to position 0. Both cubic monomials are invariant under this rotation. The first two Fourier coefficients of p, using negative exponents, are v/L,z/L. Denote them by V,Z. It suffices to prove that

    (|V|²+|Z|²)/2 + (14/5) Re(VZ²) + Re(V² conjugate(Z)) ≥ 0.

Multiply the quadratic terms by Σp_j=1 to obtain a homogeneous cubic. Its ordered coefficient at p_i p_j p_k, multiplied by ten, is
          
    5[c(i−j)+c(2i−2j)] + 28c(i+2j+2k) + 10c(i+j−2k),

where c(t)=cos(2πt/5). The [exact verifier](check_five_fourier.py) bounds 400000 times each cosine below by 400000, 123606 or −323607 according to its residue. All multipliers are positive, so the resulting rational cubic is a lower bound on the nonnegative simplex. Its symmetric trilinear form is nonnegative on all vertex triples of each of 355 subsimplices. The verifier constructs this cover by bisecting the longest edge of a simplex at its exact midpoint. Nonnegative barycentric coordinates then prove the cubic inequality on the whole simplex. The depth is at most 17.

## Applying the inequality to a Cayley graph

Use the [five fibers](FIVE_CHARACTER.md) of size h, with step densities a,b,w,w,b and least eigenvalue hℓ where ℓ=a+((√5−1)/2)b−((√5+1)/2)w. For a character η let u,v,z be its sums on the first three step slices S₀,S₁,S₂ divided by h. Inverse symmetry makes u real. On the orbit under multiplication by the given order-five character the five eigenvalues in units h are u+s_j. Thus the five-phase inequality gives

    (ℓ−u)(|v|²+|z|²)/2 ≤ (14/5) Re(vz²)+Re(v² conjugate(z)).

Across representatives of the five-element character orbits, the sums of |v|² and |z|² are b and w. The sums of u|v|², u|z|², vz², and v² conjugate(z) all vanish. Indeed each expression is invariant on each orbit. Summing over all characters counts zero-sum step triples for the four cubic expressions, which triangle-freeness excludes. The square expressions count coincident steps. Subtract the identity orbit, whose coefficients are a,b,w. The displayed inequality now requires

    ℓ[b(1−b)+w(1−w)]/2 + a(b²+w²)/2 + (14/5)bw²+b²w ≤ 0.

## The density calculation

For w>1/2 the earlier explicit half works. For w≤1/2 impose the last inequality together with b≤w, a+2b+2w≤23/20, and the signless bound from the earlier proof. The verifier covers [0,1]×[0,1/2]² in (a,b,w) by 6323 bisections. A box either violates a necessary constraint throughout, or one of the two earlier halves costs at most h²/2 throughout. For the cubic constraint use the lower endpoint for all nonnegative increasing terms, a nonpositive lower bound for ℓ, and the upper endpoint for b(1−b)+w(1−w), which increases on this range. The bounds on √5 use consecutive integers bracketing 100000√5. Every coordinate and inequality is checked with integers. This establishes the 23/100 endpoint, including nonsplit order-five quotients.
