# Erdős’s sparse-half bound for every Cayley graph of exponent five on an abelian group

Let G be a finite vector space over F₅ and let S=−S be a sum-free subset defining a simple Cayley graph. Some floor(|G|/2) vertices span at most **|G|²/50** edges. This holds in every dimension. The coefficient is sharp for this family in the limit, by the balanced five-cycle blow-ups obtained by taking both opposite cosets of a hyperplane.

The [one-character theorem](FIVE_FOURIER.md) covers ordered edge density d≤23/100. For d>6/25, Versteegen's theorem puts S in two opposite cosets, and a five-cycle half gives the result. We prove the missing interval 23/100<d≤6/25. [Versteegen, Theorem 1.4](https://arxiv.org/abs/2303.00828)

## Two characters

Choose a least adjacency character and write its five fibers as Fᵢ, of size h. Write the densities of S in them as a,b,w,w,b with b≤w. The normalized degree is d=(a+2b+2w)/5. We may assume w≤2/5. Indeed when a>0 a step in F₀ partitions F₂ into five-cycle lines, each containing at most two steps. When a=0 and w>2/5 the two-full-fibers construction costs at most (3b/2+w/2)h², since the additional half fiber has zero internal edges. As b+w≤3/5 this is at most h²/2. [Half constructions](FIVE_CHARACTER.md)

Choose a lift of the layer generator, so that the light slice in F₁ and the heavy slice in F₂ have coordinates in the kernel K. For each K-character η denote their normalized Fourier coefficients by v_η,z_η. The two heavy slices cannot sum to the negative of any light step. Fourier inversion on K gives Σ v_η z_η²=0 with a consistent choice of exponents, and the trivial character contributes bw². Cauchy–Schwarz and Parseval then give

    max_{η≠1} |z_η| ≥ L,       L² = b w³ / [(1−b)(1−w)].

In all remaining cases the density inequalities below guarantee L>(21/8)(2/5−w). Apply the [independent-set frequency lemma](FIVE_INDEPENDENT.md) to the graph on K with steps S∩F₀ and independent set given by the heavy slice. A maximizing η maps all steps of S∩F₀ to one nonzero opposite pair; this containment is automatic when a=0. The second coordinate provided by η is independent of the original character. Extend η to G. Multiplying this extension by powers of the first character rotates the heavy coefficient by any fifth root, so we may require Re z_η≥cos(π/5)L. The steps of F₀ occupy only phases ±k of this second character, with k=1 or 2.

## The scalar density cover

For reproducibility, the [verifier](check_five_all.py) covers the closed box 0≤a≤1, 0≤b≤1/2, 0≤w≤2/5. In addition to the density interval, ordering, signless bound and two half inequalities from the [five-fiber construction](FIVE_CHARACTER.md), it uses the two certified cubic inequalities from the [Fourier proof](FIVE_FOURIER.md) and its [second coefficient choice](FIVE_RIGIDITY.md). In detail, for (r,s,c,e)=(5,5,28,10) and (47,53,291,101) one must have

    ℓ [r b(1−b)+s w(1−w)] + a(r b²+s w²) + c b w² + e b²w ≤ 0,
    ℓ = a+((√5−1)/2)b−((1+√5)/2)w.

Each bisection uses outward bounds on the whole closed box. On a surviving box of side lengths at most 1/1000, the lower endpoints of b,w bound L below and 2/5−w above. The strict comparison with 21/8 succeeds on all 2,507 such boxes. An integer square root gives a downward rational bound on L at precision one millionth. Multiplying by 809/1000 and rounding down bounds Re z_η below on that box.

## Necessary inequalities on 25 cells

The two characters give a quotient onto F₅² with equal cells. Write x_p∈[0,1] for the relative step density in cell p. Inversion gives x_p=x_{−p}, leaving thirteen real variables. The means of the first three rows are a,b,w. A rational upper bound f on Re z_η is obtained by rounding each cosine upward in (1/5)Σ_j x_(2,j) cos(2πj/5). The certificate supplies integer directions (u,v,t,s) with s≤0. To bound ua+vb+tw+sf, maximize over each of the scalar boxes using its coordinate endpoints and its lower bound for Re z_η. The checker recomputes every bound in these 188 linear inequalities.

The following constraints also hold if the claimed half fails.

* The first character is least among all quotient characters. Each such eigenvalue in units of h is (1/5)Σ_p x_p cos(2π χ(p)/5), with χ in additive coordinates. The test rounds the first eigenvalue down and its competitor up.
* Every nonzero linear form on the plane gives a half with successive fiber weights 1,1,1/2,0,0. If g_p denotes twice the weight, its edge cost in units of h² is Σ_{p,q} g_p g_q x_{p−q}/200, which must exceed 1/2. These weights can be rounded by pairwise transfers. The original signless and density constraints are included as well.
* An occupied nonzero cell p supplies a step s. On any line parallel to p the five cell densities sum to at most two, since the actual cyclic lines in direction s meet S at most twice. Two cells separated by p have densities summing to at most one, by translating with s. If the zero cell is occupied, the same five-cycle argument gives x_i≤2/5 for every i.
* For three cells whose labels satisfy p+q=r the sum x_p+x_q+x_r is at most two. This follows from disjoint translates if all three are occupied, and from individual capacities otherwise. When all three are occupied the sum is at most 6/5. More precisely, take the stabilizer of the sum of the first two actual slices within the common cell kernel. Its index M is a positive power of five, with M≥5 since the third slice is occupied. Kneser's theorem gives
     
      ceil(M x_p) + ceil(M x_q) + ceil(M x_r) ≤ M+1.

  Indeed the sum occupies at least the sum of the first two occupied-coset counts minus one and leaves room for every element of the third slice. This argument works when labels repeat, using inversion to choose the sign of the third slice. If strict lower density thresholds have already forced the sum of the three ceilings at M=5 to exceed six, then M≥25 and x_p+x_q+x_r≤26/25. [Kneser's theorem](https://arxiv.org/abs/1303.3539)

## Exact contradictions

The [integer certificate](five-all-certificate.json) has a separate tree for each k. A split tests whether a density is positive, or whether it exceeds t/5 for t in {1,2,3,4}. Each branch retains a weak linear bound for the density itself; its strict branch additionally licenses the corresponding occupancy or ceiling implication. Each leaf gives nonnegative integer multipliers of valid rows. Write their sum as c·x≤b. The verifier checks the strict reverse inequality Σ min(0,c_i)>b, since every x_i belongs to [0,1]. There are 26 infeasible leaves for k=1 and 531 for k=2. The proof uses integer and rational arithmetic throughout the replay. Together these exhaust both possible second directions and establish the theorem.

Run the following with standard Python from this directory.

    python3 check_five_fourier.py
    python3 check_five_rigidity.py
    python3 check_five_independent.py
    python3 check_five_all.py
