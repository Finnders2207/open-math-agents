# Sparse halves in normal Cayley graphs on monomial groups

Let a finite group G carry a simple triangle-free Cayley graph with conjugacy-invariant connection set S. If its rational least adjacency eigenvalue occurs on a complex irreducible representation induced from a one-dimensional character, some floor(n/2) vertices span at most **287n²/14400** edges. This includes every such graph with rational least eigenvalue on a finite monomial group, in particular every finite supersolvable or nilpotent group. For the representation-theoretic implication see [Serre, §3.1, Theorem 3](https://www.college-de-france.fr/media/jean-pierre-serre/UPL3821667391778701726_6___Bounds_for_the_orders.pdf).

## Induction and independent coset rotations

Write the representation as Ind_H^G ψ, set k=[G:H] and m=ord(ψ), and assume S is nonempty. In the induced function model, the left translates of the function supported on H and equal to ψ there span a copy of the induced representation (up to complex conjugation according to convention). The adjacency acts as a scalar there because the connection sum is central and left and right convolution agree. By hypothesis the scalar is the least eigenvalue. Its restriction to H shows that ψ is an eigenvector of Cay(H,S∩H) with the same absolute, unnormalized eigenvalue. No vector of the induced graph can give a smaller Rayleigh quotient, since it extends by zero. The eigenvalue is negative, so ψ is nontrivial and m≥2.

Denote the degree and least eigenvalue of the full graph divided by n by d and λ. In H use the balanced consecutive signs on ψ-fibers, with a zero fiber for odd m, as in the [cyclic arc proof](RATIONAL_CHARACTERS.md). Randomly choose a primitive power and cyclic shift independently on each left coset of H. Every vertex has mean sign zero and every coset has total sign zero in every realization. Edges joining different cosets therefore contribute zero in expectation to the sign quadratic form. Within a coset, write x_j for the relative densities in the m character fibers, y_t for their average over residues of order t, and α_t for the sum of the sign autocorrelations at these residues. The difference between the expected internal quadratic form divided by |H|² and the internal least eigenvalue divided by |H| is

    E_m = (1/m) Σ_{t|m} (α_t−μ(t)) y_t.

Indeed, primitive powers of ψ have equal eigenvalue because that eigenvalue is rational. There are k cosets, and |H|/n=1/k. Hence the minimum normalized half cost β satisfies

    8β ≤ d + λ + E_m/k,             d + λ ≤ 7/50.

The second inequality is [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503). Each sign profile corresponds to weights (1+s)/2. Moving mass between pairs of fractional vertices and then dropping the last fraction gives a floor-sized half without increasing the cost.

For each j one has x_j+x_{2j}≤1. A translate of S∩F_j by any of its elements avoids S∩F_{2j}; the empty case is immediate. Doubling permutes the residues of each odd order, so y_t≤1/2 at every odd t. At even t use y_t≤1. For m≥64·2^ω(m) the absolute divisor bound in the cyclic arc proof gives E_m≤1/64. For the other 324 orders the [exact calculation](check_normal_quotients.py) bounds E_m by 1/36 except at m=3. Here ω counts distinct prime factors.

At m=3 write x,w,w for the fiber densities. In H the forward slice is conjugacy-invariant, so the [three-layer cubic inequality](NORMAL_THREE_LAYERS.md) gives x≤w−3w² and w≤1/3. Direct substitution of α₁=2/3, α₃=−2/3 yields E₃=(w−x)/9≤1/27. Thus whenever k≥2 the full coefficient is at most (7/50+1/54)/8=107/5400, below 287/14400.

## A linear least character in the full group

For k=1 the previous [rational arc theorem](RATIONAL_CHARACTERS.md) works for every order except 3 and 6 on arbitrary groups. Normality gives the [order-three theorem](NORMAL_THREE_LAYERS.md). We extend the [order-six gap proof](RATIONAL_GAP.md) here.

Use its notation a,b,w,c,w,b for the densities and h=n/6. The formulas for the cost of three consecutive fibers, the eigenvalue and the signless bound use only the quotient layers. It remains to treat w−b>7/20. In the even subgroup E put B=S∩F₂ and let P be the right stabilizer of B². The set B is conjugacy-invariant, so P is normal in E. Since B² is nonempty and contained in F₄, P lies in F₀. In E/P the image U of B has size r and its square has trivial right stabilizer. The normal product-set theorem of Arad, Fisman and Muzychuk gives |U²|≥2r−1. Indeed the normal subgroup supplied by that theorem stabilizes U² and must be trivial. [Order Evaluation of Products of Subsets in Finite Groups and Its Applications, I](https://doi.org/10.1006/jabr.1996.0191)

Put L=F₀/P and M=|L|. As B² is a union of whole P-cosets and avoids B inverse, |U²|≤M−r. From 7M/20<r≤(M+1)/3 we get 3r=M+1, |U²|=2r−1, and M in {2,5,8,11,14,17}. Cauchy's theorem supplies an order-three complement to L in E/P since 3 does not divide M. Choose its generator in F₂/P. This realizes E/P as L semidirect C₃, with U a conjugacy-invariant subset of the generator coset.

For these M, the groups L consist of the cyclic groups, the other four groups of order eight, and the dihedral group of order fourteen. The [quotient checker](check_normal_quotients.py) constructs all automorphisms σ of these groups with σ³=1 from their images on generators, verifies every product, and builds each semidirect product explicitly. It checks every r-subset of the generator coset for conjugacy invariance, square size 2r−1, disjointness from its inverse, and trivial stabilizer of its square. Across 83 nonabelian actions there are zero admissible supports.

In each remaining case E/P is abelian. The [33-support rational Rayleigh check](check_order_six_gap.py) now applies verbatim on E/P. Each occupied P-coset is more than half full because its total missing mass is at most r−wM<1/2. Thus the step set in F₀ avoids the full difference cosets of occupied positions. Rayleigh vectors on E/P lift to E and extend by zero to the full group; the estimates c≤1/2 when a>0 and c+w≤1 when b>0 are disjoint-translate counts in any group. These are all uses of the ambient group in the [order-six proof](ORDER_SIX_CHARACTER.md). The three consecutive fibers therefore cost at most 287h²/400, as required.
