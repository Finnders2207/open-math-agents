# The sparse half for a least order-five character at density at most 0.227

Let G be a triangle-free abelian Cayley graph on n vertices and d its degree divided by n. If a character of order five attains the least eigenvalue, then d≤227/1000 suffices for the n²/50 bound. For elementary abelian groups of exponent five the same conclusion holds also for d>6/25. Thus only the interval (0.227,0.24] remains for this family.

Write h=n/5 and a,b,w,w,b for the relative step densities in the five character fibers F₀,…,F₄. The first power and the second power of the character interchange the cosine coefficients of b and w. Minimality of the first gives b≤w. If w>1/2 then S₂−S₂ fills F₀ and S₂+S₂ fills F₄, where Sᵢ=S∩Fᵢ. Triangle-freeness gives a=b=0. Layers with weights 1,1,1/2,0,0 then cost wh²/2≤h²/2, as required. Assume w≤1/2 below.

Take F₀ and F₁ in full. A vertex in either F₂ or F₄ has exactly (b+w)h neighbors in the two full fibers. We need h/2 more mass. The edges in the full fibers, and all edges from these fibers to the added mass, cost exactly (a+3b/2+w/2)h². Two choices control the remaining internal cost.

* A translate of the independent neighborhood S occupies (b+w)h vertices in F₂∪F₄, and a possibly different translate occupies (a+w)h there. These counts follow from the layer pairs (2,4) and (0,2). When w+max(a,b)≥1/2, use h/2 mass from the larger independent set. Its internal cost is zero.
* Otherwise take the independent set S₂ of relative mass w in F₂ and fill the remaining vertices of F₂ with uniform weight z=(1/2−w)/(1−w). Its induced graph is regular of degree ah. Edges incident with S₂ have mass aw in units h² and the remaining edges have mass a/2−aw. The added cost is zaw+z²(a/2−aw)=(a/8)(1−w²/(1−w)²).

The degree condition gives a+2b+2w≤227/200. The signless Laplacian bound, in units h, gives

    2a + ((3+√5)/2)b + ((3−√5)/2)w ≤ 7/10.

This follows by adding the degree and the order-five eigenvalue. [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503)

The [rational checker](check_five_character.py) partitions 0≤w≤1/2 into 4096 closed intervals [l,r]. It weakens the two irrational coefficients to 261803/100000 and 38196/100000, respectively. In the constraints replace w by l for an upper bound on available degrees and impose b≤r. In the second case also a,b≤1/2−l. In the cost replace w/2 by r/2 and the squared ratio by l²/(1−l)². The resulting objective is linear in a,b over a bounded polygon. Intersecting each two boundary lines and testing feasibility gives a largest upper bound of 3537217889/7075686400, below 1/2. Thus the half costs at most h²/2=n²/50. Pairwise fractional rounding gives a floor-sized vertex set.

For Γ=F₅ᵏ, every nontrivial character has order five. Above density 6/25, Versteegen's theorem places S in two cosets of an index-five subspace. Inversion symmetry and positive density force the two cosets to be a nonzero opposite pair. The graph is a subgraph of a balanced blow-up of C₅. In cyclic order on that quotient use weights 1,0,1,0,1/2. The only contributing pair has product 1/2, giving at most h²/2 edges even in the full blow-up. [Versteegen, Theorem 1.4](https://arxiv.org/abs/2303.00828)
