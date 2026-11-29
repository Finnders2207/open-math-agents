# Dense ternary slices in abelian Cayley graphs of exponent six

Let G be a finite triangle-free Cayley graph on an abelian group Γ of exponent dividing six. Use d=2e/n² and β for its minimum fractional half cost in units of n². The following conclusions use the [order-two and order-six results](SIX_FIBERS.md).

* Every such graph with d≥71/300 satisfies β≤1/50.
* Every such graph with an equitable proper four-coloring satisfies β≤1/50 at every density. This includes every graph on F₂² × F₃ʳ for arbitrary r. More generally it suffices that the projection of the steps to the binary factor avoids the kernel of some linear map onto F₂².
* If a least character has order three, a possible counterexample must have within-layer step density strictly between 8/375 and 2/25.

A character of order three splits Γ as K × F₃. Write A for the set of kernel steps and B for the kernel coordinates of steps at ternary coordinate 1. Put x=|A|/|K| and w=|B|/|K|. The other slice has steps −B. No symmetry of B is required.

## A dense slice forces bipartiteness

If w>1/3, G is bipartite. Indeed B+B avoids −B. Let H stabilize B+B and let M=[K:H]. The r occupied cosets of B satisfy r>M/3. Their sumset is aperiodic, misses their negatives, and has at least 2r−1 elements by Kneser's theorem. Therefore 3r≤M+1. This forces M≡2 modulo 3. In particular K/H is an elementary abelian 2-group, since |K| has prime divisors only two and three and its exponent divides six. [Kneser's theorem](https://arxiv.org/abs/1303.3539)

Write C for the image of B in this quotient. It is sum-free and has density greater than 1/3. We give the binary argument explicitly. Form the Cayley graph with steps C. In a shortest odd cycle of length l≥5 every vertex meets at most two cycle vertices. For an outside vertex with three or more neighbors, the cyclic gaps are each at least two by triangle-freeness, and some gap is odd. That gap plus the two edges through the vertex gives a shorter odd cycle. A chord likewise gives a shorter odd cycle, so the assertion holds for vertices on the cycle. Counting incidences with the cycle gives density at most 2/l. Thus l must be five. The five steps sum to zero and any four are independent over F₂. A proper nonempty dependency would give an odd dependency of size one or three, directly or by taking the complement. On their four-dimensional span the five generators give the graph with steps 1,2,4,8,15 in binary notation. Its independence number is five, as the [exhaustive check](check_ternary_density.py) verifies on all 65,536 subsets. The step set C is independent in its Cayley graph. Each coset of this span therefore contains at most five members of C, contradicting density greater than 1/3. The graph is bipartite. Equivalently C lies in the nonzero coset of a linear functional. Indeed the parity of the length of a word in C defines a linear functional on its span, which extends to the whole binary group.

Pull the functional back to K. The set B occupies more than half of its nonzero coset, so B−B equals the zero coset. Triangle-freeness forces A to miss B−B. All steps in all three layers therefore change this binary sign. This proves the assertion for any ternary character.

## Applying the least character

Order two and six were settled in the previous note. For a least character of order three, the signless Laplacian theorem gives 2x+w≤21/50 and d=(x+2w)/3. If G is nonbipartite, w≤1/3 by the lemma. It follows that

    d ≤ (21/100 + 3w/2)/3 ≤ 71/300.

Equality at 71/300 cannot occur because d=|S|/|Γ| and 5 does not divide |Γ|.

For an equitable proper four-coloring, select two of its four colors uniformly. Each outcome has mass one half and each edge survives with probability 1/6, so β≤d/12≤71/3600<1/50 in the remaining ternary case. For Γ=F₂² × F₃ʳ no step can have zero binary projection. A nonzero such step has order three and together with its inverse would form a triangle. The four binary fibers are therefore an equitable proper coloring.

Taking one full ternary layer and a uniform half of a second costs 5x/8+w/2 in units of |K|². The target in those units is 9/50. The bound w≤1/3 settles x≤8/375, and 2x+w≤21/50 settles x≥2/25. Fractional halves give the floor-sized vertex conclusion by pair rounding as in the previous note.
