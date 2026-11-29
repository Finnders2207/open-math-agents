# Sparse halves from characters of order a power of two

Write β for the minimum number of edges in a set of n/2 vertices, divided by n². All groups below have even order. For a regular graph let d be its degree divided by n, and λ the smallest adjacency eigenvalue divided by n. Thus d+λ is the smallest signless Laplacian eigenvalue divided by n.

## An exact half for a rational eigenvalue

Suppose a nonempty regular graph has a least adjacency eigenvector f whose entries are roots of unity of order dividing 2ᵏ, and its least eigenvalue is rational. Then

    β = (d+λ)/8 ≤ 15/752 < 1/50.

The signless Laplacian bound of Cai, Chen and Zhang further gives β ≤ 7/400. In particular the conclusion holds for every triangle-free Cayley graph on a finite abelian 2-group whose least adjacency eigenvalue is rational. The exact identity holds without the triangle-free assumption, which is needed for the two numerical estimates. The edgeless case is immediate. [Balogh, Clemen, Lidický, Norin and Volec](https://doi.org/10.1137/22M150767X), [Cai, Chen and Zhang, preprint](https://arxiv.org/abs/2610.14503)

Indeed, take ζ primitive of order m=2ᵏ≥2. The first m/2 powers of ζ form a rational basis of its cyclotomic field since its minimal polynomial is X^(m/2)+1. Send every one of these basis vectors to +1 by a rational-linear functional L. The other m/2 powers then have image −1. Applying L to each row of Af=nλf gives a sign vector s with As=nλs. Since the graph is regular and has edges, λ<0<d, so s sums to zero. Its positive set has exactly n/2 vertices. For any balanced sign vector u the cost is (d+uᵀAu/n²)/8. Rayleigh's inequality supplies the lower bound, and s realizes equality. Characters diagonalize adjacency in the abelian Cayley case. This also extends the same statement to normal Cayley graphs of finite 2-groups with rational least eigenvalue: choose an irreducible representation attaining that eigenvalue; the central connection-set sum acts by this scalar. Such a representation is induced from a linear character and has a monomial basis with dyadic root entries. The first coordinate of π(g) applied to the all-ones vector is consequently a dyadic root at every g, and furnishes the required eigenfunction. [Serre, discussion of monomial representations of finite p-groups](https://www.college-de-france.fr/media/jean-pierre-serre/UPL3821667391778701726_6___Bounds_for_the_orders.pdf)

## An order-eight character, including irrational eigenvalues

Consider a triangle-free abelian Cayley graph. Suppose one character attaining its least eigenvalue has order eight. Its equal fibers Fᵢ each have h=n/8 vertices. Write xᵢ=|S∩Fᵢ|/h for the inverse-closed connection set S, and use x₋ᵢ=xᵢ. The calculation below yields at every density

    β ≤ 7/400 + (√2−1)/128 < 0.020737.

Together with the order-two and order-four cases, this holds for every triangle-free abelian Cayley graph on a group of exponent dividing eight. Those lower orders have a rational least eigenvalue: for order four the two imaginary contributions cancel in an inverse-closed set.

For the order-eight case, the Erdős bound β≤1/50 holds unless simultaneously

    4(1+√2)/25 < x₃−x₁   and   x₃ ≤ 1/2.                  (1)

To prove this, the normalized eigenvalues of the first and third powers of the character are

    λ₁ = [x₀−x₄+√2(x₁−x₃)]/8,    λ₃ = [x₀−x₄−√2(x₁−x₃)]/8.

Minimality of λ₁ gives x₃≥x₁. Choose the four consecutive fibers 0,1,2,3. This half costs (2x₀+3x₁+2x₂+x₃)/64 by counting its six unordered fiber pairs and four internal contributions. Using 8d=x₀+2x₁+2x₂+2x₃+x₄, this is exactly

    (d+λ₁)/8 + (√2−1)(x₃−x₁)/64.

The signless Laplacian bound gives the first term at most 7/400. This proves the threshold for x₃−x₁ and the uniform estimate whenever x₃≤1/2.

If x₃>1/2, both S₃−S₃ and S₃+S₃ fill their respective fibers by the pigeonhole principle, where Sᵢ=S∩Fᵢ. Triangle-freeness is equivalent to (S+S)∩S being empty. Hence x₀=x₂=0. Choosing all even fibers gives cost x₄/32, which meets the target for x₄≤16/25. For larger x₄, the sum S₄+S₅ fills F₁ since x₄+x₅>1, so x₁=0 as well. Now the consecutive-fiber half costs only x₃/64≤1/64. This completes the proof. The [integer checks](check_dyadic_halves.py) exercise these constructions directly on finite Cayley graphs.
