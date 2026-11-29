# Sparse halves for abelian Cayley graphs of exponent six

Every finite triangle-free Cayley graph on an abelian group of exponent dividing six has a set of ⌊n/2⌋ vertices spanning at most n²/50 edges. The new case is a least adjacency eigenvalue attained by a character of order three. In fact, for **every** finite abelian group with such a least character, a fractional half spans at most **3n²/160** edges. The latter assertion has no exponent restriction and follows from character orthogonality alone.

## The order-three estimate

Let Γ have order n, let the connection set S be inverse-closed with 0 outside S, and let χ be a least character of order three. Write ω=exp(2πi/3). Put A=S∩{χ=1} and B=S∩{χ=ω}. The third slice is −B. Let h=n/3, x=|A|/h, w=|B|/h. The degree is h(x+2w), and the eigenvalue at χ is h(x−w). The empty graph is immediate. Otherwise the least eigenvalue is negative, since the adjacency matrix has zero trace and positive degree, so w>0.

For every character η put u=h⁻¹Σ_{s∈A}η(s) and v=h⁻¹Σ_{s∈B}η(s). The number u is real. Replacing η by ηχ fixes u and multiplies v by ω. Take one representative from each orbit of three characters, using the identity for its orbit. Orthogonality gives three identities over representatives:

    Σ |v|² = w,         Σ u|v|² = 0,         Σ v³ = 0.

Indeed each summand is invariant within an orbit, so sum over all characters and divide by three. The first sum counts equal elements of B. The second counts triples a+b−c=0 with a∈A and b,c∈B. The third counts triples in B summing to zero. Both triple counts vanish because S is inverse-closed and the graph is triangle-free. Sampling the three elements with possible repetitions causes no exceptions: any three nonzero steps summing to zero give a triangle.

The three orbit eigenvalues divided by h are u+2 Re(ωʲv), j=0,1,2. For v≠0,

    minⱼ Re(ωʲv) ≤ Re(v³)/|v|².

To check it, rotate v by a cube root of unity until its argument differs from π by δ with |δ|≤π/3. The two sides are −|v| cos δ and −|v| cos(3δ). Since χ is least, this gives (x−w)|v|²≤u|v|²+2 Re(v³) on every nonidentity orbit, also when v=0. Subtracting the identity orbit (u,v)=(x,w) in the three sums yields

    (x−w)(w−w²) ≤ −xw²−2w³,    hence    x ≤ w−3w².

This derivation works unchanged when the kernel of χ has no direct complement.

Take one whole χ-fiber, give every vertex of a second fiber weight 1/2, and take none of the third. Its total weight is n/2. In units of h² its edge cost is 5x/8+w/2. The full and half fibers contribute x/2 and x/8 internally, respectively. The cross contribution is w/2. Therefore its cost is at most

    (9w−15w²)/8 = 27/160 − (15/8)(w−3/10)².

Division by nine gives the claimed 3/160 in units of n². For the integer-sized half, move weight between fractional coordinates until one becomes integral. The edge objective on each such transfer interval is concave, so some endpoint has no greater cost. Drop the final fraction if n is odd.

## Completing the exponent-six case

A nonempty graph on a finite abelian group of exponent dividing six has a least character of order two, three or six. The [order-two and order-six proof](SIX_FIBERS.md) establishes the 1/50 conclusion in the other two cases, using the signless Laplacian bound and Kneser's theorem. The argument above supplies the remaining order. [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503)

The [exact arithmetic check](check_ternary_fourier.py) verifies the three Fourier identities and the eigenvalue estimates on small groups, including nonsplit ternary quotients. It also checks the half cost by summing actual edges.
