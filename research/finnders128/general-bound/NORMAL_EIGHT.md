# The sparse half for all normal Cayley graphs of exponent dividing eight

Every finite simple triangle-free normal Cayley graph on a group of exponent dividing eight has a set of floor(n/2) vertices spanning at most **n²/50** edges. Here normal means that the connection set S is closed under conjugation. This allows noncommutative groups and irrational least eigenvalues.

The group G is a 2-group by Cauchy's theorem. Its irreducible representations are induced from linear characters by [Blichfeldt's theorem](https://www.college-de-france.fr/media/jean-pierre-serre/UPL3821667391778701726_6___Bounds_for_the_orders.pdf). Choose such a representation attaining the least eigenvalue, let H be the inducing subgroup and ψ its character of order m, and let k=[G:H]. An empty graph is immediate. The [induced-function argument](NORMAL_RATIONAL_CHARACTERS.md) gives a global least eigenvector supported on H and equal to ψ there. At m=2,4 its eigenvalue on H is rational and is the full least eigenvalue, so the rational theorem suffices. The [irrational induction theorem](INDUCED_IRRATIONAL.md) handles k≥3 in all orders. Two cases remain.

## An inducing subgroup of index two

The following argument for k=2 and m=8 works without any exponent restriction on G. Let h=|H|/8. Write x_j for the relative density of S in the j-th ψ-fiber of H, w=x₃=x₅ and y=x₁=x₇. Normalize the degree and the least eigenvalue of the *whole* graph by n, calling them d and λ. Rotate the consecutive four-fiber sign independently on each of the two cosets. As in the [order-eight arc proof](DYADIC_HALVES.md) the excess of the internal sign quadratic form over the least eigenvalue, in units normalized by |H|, is (√2−1)(w−y)/8. Thus

    8β ≤ d+λ+(√2−1)(w−y)/16,       d+λ≤7/50.

Failure would imply w−y>(8/25)(1+√2)>77/100. In particular w>1/2, so the heavy slice and its inverse fill their product and square fibers by multiplication. Triangle-freeness gives x₀=x₂=x₆=0. Using the parity sign (−1)^j in each coset with independent random overall signs, the internal excess in units normalized by |H| is now

    [2x₄−(2+√2)y−(2−√2)w]/8.

Half this excess enters 8β. If x₄≤3/10, it is less than 1/25 before halving (use 2−√2>1/2 and w>77/100). Otherwise x₄+w>1, so the product of the steps at 4 with those at 5 fills phase 1 and y=0. The steps in H are now supported on phases {3,4,5}.

For g outside H consider the conjugate ψ' on H. Normality of H and S gives the same three allowed phases for ψ'. If ψ' is nontrivial on ker ψ, its values on a fixed ψ-fiber fill a coset of a nontrivial subgroup of Z₈ with uniform multiplicities. Every such coset is a union of antipodal pairs, each meeting {3,4,5} at most once. This contradicts w>1/2 on phase 3. Thus ψ'=ψ^u for an odd u, and the heavy phase 3 forces u=±1. Equality ψ'=ψ would make the induction reducible: the two coordinate lines have identical H-action, and diagonalizing the operator representing g then gives invariant lines. Hence u=−1.

Write K=ker ψ. In G/K, the rotation r generates H/K of order eight and a lift t from the other coset inverts r. Its square is a rotation fixed by inversion, hence an even power of r. Conjugating r^j t by r shifts j by two. Thus the external step densities in these eight K-cosets have a common even value and a common odd value; denote their mean by z. This z is the external degree divided by |H|. If one parity is empty, the parity character on H/K extends to G/K with freely chosen sign on t, using that t² is even. Choose its sign so all external steps reverse it. Only the steps at internal phase 4 can preserve it, so β=x₄/64≤1/64. The same conclusion holds if both parities are empty.

If both parities occur, every outside vertex has neighbors in all phases of H, with the two relative densities alternating. Fix one such external vertex. Each of its neighbors in a phase forbids the vertex's other neighbors from a proportion w of the phase three steps away. Thus both external densities are at most 1−w. In fact at least one is ≤1/5.

For the latter assertion, suppose both exceed 1/5. Choose equally large subsets A,B of the vertex's neighborhoods in phases 0,3, of size q>h/5. Their difference product A inverse times B avoids the internal heavy steps in phase 3 and has size at most (1−w)h<23h/100<3q/2. We use the elementary equal-size product lemma. If |X|=|Y|=q and |XY|<3q/2 then XY has the size of a subgroup of the ambient group. Indeed two right translates of X by elements of Y overlap in more than q/2 points, and the corresponding statement holds for left translates of Y by elements of X. These observations give X inverse times X = Y times Y inverse = D. For each u in D the overlap of Y and uY has size greater than q/2. For u,v in D the large overlaps in Y show that Y meets uvY, so D is closed under multiplication. Summing overlap sizes gives |D|<2q. As X and Y lie in a left and a right coset of D respectively, their product fills that double translate of D. In our application to X=A inverse and Y=B the subgroup lies in K. Its order would be strictly between h/5 and h/4, impossible by Lagrange's theorem. This proves the assertion.

The consecutive four-fiber half in H now costs wh² (the only contributing steps are at ±3). Using independent copies on both cosets gives 8β≤(z+w/8)/2. For 77/100<w≤4/5 we have z≤(1/5+1−w)/2, so z+w/8≤3/5−3w/8<8/25. For w≥4/5 use z≤1−w to get z+w/8≤1−7w/8≤3/10. This proves the degree-two case.

## A linear least character

Proceed by induction on |G| for the theorem as a whole. In the case k=1, m=8 use the [eight-fiber induction](EXPONENT_EIGHT.md) with B=S∩F₃ and K=F₀. Its initial cuts count edges purely by quotient phases and use disjoint translates, so remain valid. The step replacing F₀ by a random half of F₀∪F₄ calls the induction hypothesis on a strictly smaller normal Cayley graph of exponent dividing eight.

For clarity, the other ingredient of that induction is the following quotient reduction. For each nonempty forbidden slice at 0 or 2 take the right stabilizer P of BB inverse or BB respectively. Each product is conjugacy-invariant in G and lies in a single fiber, so P is normal in G and contained in K. In G/P the relevant product has trivial right stabilizer. The normal product-set theorem gives its size at least 2r−1 where r is the number of occupied B-cosets. This replaces every invocation of Kneser in the numerical inequalities (2) and (3) and in the two endpoint arguments of the eight-fiber induction. [Arad, Fisman and Muzychuk](https://doi.org/10.1006/jabr.1996.0191)

Put M=[K:P] and L=K/P. A lift of a generator of Z₈ has order eight by the exponent hypothesis, so G/P is a semidirect product of L with Z₈. When this product is abelian, all cuts in the abelian proof are signs on this quotient and pull back unchanged. All support constraints there follow from forbidden products and the fact that two more-than-half-full cosets fill their product. In particular, if the two products have stabilizers of equal index and each occupied P-coset is more than half full, both products are unions of P-cosets, so the two stabilizers coincide.

The remaining finite task concerns nonabelian semidirect products. Write R for the projection of B in phase 3. At M=2 the quotient is automatically abelian. At M=4 the relevant product has trivial stabilizer and misses a point, so r=2 and either |RR inverse| or |RR| equals 3. At the M=8 endpoint of the induction, both product sizes equal 7 for r=4. At the M=16 endpoint both equal 13 for r=7. These are the only three required tests. The full numerical reduction and treatment of larger indices are in [the eight-fiber proof](EXPONENT_EIGHT.md). The set R is closed under conjugation by the full quotient because B is.

The [GAP checker](check_normal_eight.g) takes all small groups L of the stated orders, and one representative τ of every conjugacy class of Aut(L) with order dividing eight. Conjugate actions give isomorphic extensions preserving the phase labels. It discards abelian semidirect products and tests the exponent of every x r^i in the remainder. Identifying phase 3 with positions x r³, conjugation by r acts as τ on x and conjugation by g in L sends x to g x τ³(g inverse). Every invariant support is a union of the orbits of these permutations. The checker enumerates all such unions of size r and directly counts the products using x y inverse and x τ³(y).

| Kernel size | Nonabelian actions of exponent dividing eight | Invariant supports of required size | Supports meeting the product-size conditions |
|---:|---:|---:|---:|
| 4 | 2 | 4 | 0 |
| 8 | 18 | 76 | 0 |
| 16 | 130 | 2422 | 0 |

Thus all quotient cases that can actually occur are covered by the existing abelian certificates. This completes the induction. Run the checker with GAP 4 and the SmallGrp package.
