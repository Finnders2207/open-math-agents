# A Fourier stability bound for independent sets in exponent-five Cayley graphs

Let S be a nonempty inverse-closed sum-free subset of K=F₅ʳ of density d, and let B be any independent set of density w in Cay(K,S). Put c=(3+√5)/2. If

    d w³ > c² (1−d)(1−w)(2/5−w)²,

then S lies in a pair of opposite cosets of an index-five subspace. Thus the graph maps linearly to a five-cycle and has a sparse half. In particular, every triangle-free Cayley graph on F₅ʳ with an independent set of size at least 7n/20 has the conjectured n²/50 sparse half. Indeed the [five-phase theorem](FIVE_FOURIER.md) covers d≤23/100. Above that density the displayed strict inequality holds at w=7/20 even with c enlarged to 21/8, and continues to hold as d,w increase up to w=2/5.

The following stronger frequency statement is also useful. Normalize Fourier coefficients by 1/|K|. If a nontrivial character ψ has

    |Fourier(1_B)(ψ)| > c(2/5−w),

then ψ maps S into a single pair of mutually inverse nonidentity fifth roots.

To prove this, any s∈S induces five-cycle lines along which B contains at most two points, so w≤2/5. If ψ vanishes in additive coordinates on all steps, the B density in each ψ-fiber is at most 2/5 by the same line count. Subtract this constant from the five densities in the Fourier sum and use the triangle inequality to get the upper bound 2/5−w. Otherwise, if the character values on S do not lie in one nonzero opposite pair, choose s,t∈S with additive values of different absolute residue types, one possibly zero. They are independent vectors. In the nonzero, nonequivalent case any dependence would put both a step and its double in S, contrary to sum-freeness.

On an affine coset of their span the restriction I of B is an independent set of the 5 by 5 toroidal grid. After interchanging or negating basis vectors and choosing a primitive fifth root to normalize one phase, the two values have additive coordinates (1,0) or (1,2). For each such independent set and each fifth root ζ of order five,

    |Σ_{(i,j) in I} ζ^(i+kj)| ≤ c(10−|I|),     k=0 or 2.

The [25,531-set exact enumeration](check_five_independent.py) considers all compatible five-tuples of independent row masks, including the wrap-around condition. To allow all choices of primitive root, conjugation changes the overall sign of the exponent, and replacing ζ by ζ² exchanges the two nonzero phase types. For k=0, the row counts are at most two, so subtracting two in each of the five rows gives the stronger coefficient one for every primitive root. For k=2, multiplying (1,2) by two gives (2,−1); interchange the axes and negate one of them to recover (1,2). The exact comparisons are in Q(√5). Summing the coset estimates and dividing by |K| proves the frequency statement.

Finally, put u_η=Fourier(1_S)(η) and v_η=Fourier(1_B)(η). Independence gives Σu_η|v_η|²=0 by orthogonality. The identity term is dw². Parseval and Cauchy–Schwarz give

    dw² ≤ max_{η nontrivial}|v_η| · √(d(1−d)w(1−w)).

Under the numerical hypothesis in the theorem, a frequency exceeds the stated stability threshold. Its projection provides the claimed five-cycle quotient.
