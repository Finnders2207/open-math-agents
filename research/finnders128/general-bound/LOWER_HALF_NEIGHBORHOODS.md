# A lower bound on degrees into one independent set forces a sparse half

There is an absolute ε>0 with the following property. Let A be any nonempty independent set in a finite triangle-free graph G on n vertices. If the mean over vertices y outside A of

    max(0, 1/2 − |N(y)∩A|/|A|)

is at most ε, then some floor(n/2) vertices span at most n²/50 edges. An empty complement is immediate. In particular it suffices that every outside vertex sees **at least half** of A, at every size of A. In this exact case the only graphs attaining fractional half cost n²/50 are the uniform five-cycle and Petersen blow-ups, and each has an independent set realizing the hypothesis. The tolerance is existential.

The [exact-half theorem](ONE_SIDED_HALF.md) allowed a small mean absolute deviation. The positive deviations can now be arbitrarily large. No symmetry, maximality of A, or restrictions on the number and sizes of the outside classes are needed.

## Complementary pairs and isolated vertices

First assume the exact lower bound. Two adjacent outside vertices have disjoint A-neighborhoods, so they must see complementary halves of A. Group the vertices with complementary half-neighborhoods into pairs of classes. Place the remaining, isolated outside vertices in H (one-sided classes may all be placed there). We may add all edges from H to A and complete each permitted outside bipartite rectangle. This gives a triangle-free supergraph, and a sparse half there also works in G. In a pair, every vertex of one sign sees precisely one half of A, and the other sign sees its complement. Edges from one pair to another and from H to the paired vertices are absent. The argument permits any distribution of the crossing neighborhoods within A.

Normalize vertex mass to total ten and unordered edge cost to units of n²/100, so the half has mass five and the target is two. We work with vertex fractions and write β for the minimum normalized half cost. Pairwise endpoint rounding followed by dropping any last fractional vertex gives the desired floor size. Assume β≥2 and seek all possibilities. The maximum independent mass is at most four: above four, the independent-set completion bound is strictly below two, with an independent half once the mass reaches five. In particular |A|≤4. [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)

Write |A|=4−2d. Let M_i≥l_i be the two outside masses of pair i, q_i=M_i−l_i, and s=Σl_i. Put

    s=3+d−k,        2k=|H|+Σq_i,        z=2−d−k.

The mass of H and all heavier signs is 3+d+k. It is independent, so 0≤d, 0≤k and d+k≤1. In particular z≥1, and taking that independent set and adding z from the lighter sides always gives a half. Write M=max M_i and fix a maximizing pair i, with l_i=m and q_i=q. There must be a pair since otherwise the outside is independent of mass at least six. The outside construction gives

    zM ≥ 2.                                                       (1)

Another half takes M and its missing half of A (mass 2−d), then fills from H and the other heavier signs. Their available mass is 3+d+k−M, and only 3+d−M is needed. If the latter is nonpositive the initial independent set already suffices. The fill has degree at most 2−d into the selection, giving

    (2−d)(3+d−M) ≥ 2.                                            (2)

## Two choices of outside signs

Consider any pair with heavy mass W and excess v. Use its heavy sign, and from every other pair take one sign truncated to its lighter mass. In the absence of a prescribed sign take the two possibilities equiprobably. The total outside mass is s+v.

If v≥k, set e=v−k. The needed A mass is 2−d−e, nonnegative since e≤k≤1−d. Take it from the missing half of A. Every uniformly oriented other pair costs in expectation half its selected outside mass times the chosen A mass. Therefore

    2 ≤ (2−d−e)(3+d+e−W)/2.                                     (3)

This forces W≤1: at W=1 the product on the right is [4−(d+e)²]/2 and it decreases strictly in W. In particular whenever M>1 the maximizing pair has q<k.

For the maximizing anchor with r=k−q>0, fix any other pair j and write n_j=l_j. Choose a sign of j whose missing A-half has intersection at least (2−d)/2 with the missing A-half of the anchor. Truncate that sign to n_j. Use uniformly random truncated orientations for the rest, of total mass 3+d−r−M−n_j. A zero-weight second pair can always be used if necessary.

Take the whole missing half of A for the anchor and another r from its positive half. Choose those additional vertices to avoid the sign of j as far as possible. If w is the mass missed by both, the first half taken hits mass 2−d−w of the j-sign, and there is exactly that same mass missing j in the anchor's positive half. Thus the total selected A mass that hits the j-sign is max(2−d−w,r)≤(2−d)/2, since r≤k≤1−d. The anchor hits mass r. Averaging only the remaining signs now gives

    2 ≤ Mr + (2−d)n_j/2 + (2−d+r)(3+d−r−M−n_j)/2,
    r n_j ≤ 2−d−d² + (1+2d)r − r² − (2−d−r)M.                   (4)

## Concentrating all outside edges

First consider d+k>0. Equation (1) makes M>1, so r>0 by (3), and k>0. Divide the right side of (4) by r. It is increasing for 0<r≤k: its derivative is [(2−d)(M−1)+d²]/r²−1, nonnegative since (1) gives (2−d)(M−1)≥k≥k². In particular every other lighter side has mass bounded by B, where

    kB = 2−d−d²+(1+2d)k−k²−zM.

We have B≥0 and (1) gives B≤1−k+2d−d(1+d)/k. Hence every other heavier side is at most 1+E, with

    E=max(0, d(2k−1−d)/k).

Indeed a pair with excess at least k has heavier mass at most one by (3); otherwise add its excess, less than k, to the bound B. Also M≥1+E. For E>0 we have k>(1+d)/2 and E≤d, and (1) gives M≥2/z>1+d since z<3(1−d)/2. For E=0 this follows from M>1.

A half entirely outside A can omit 1+2d mass from the lighter sides, first omitting from the largest anchor's lighter side m. If m≤1+2d the resulting cost is at most (1+E)z, strictly below two: for E=0 use d+k>0, and for E>0 use z<3(1−d)/2 and 1+E≤1+d. Consequently m>1+2d. Omitting all 1+2d from that one side gives

    2 ≤ M(M−1−2d)+(1+E)(3+d−k−M),                                (5)
    2 ≤ M(M−1−2d)+B(3+d+k−M).                                    (6)

For (5), before replacing m by M the bound is M(m−1−2d)+(1+E)(s−m); it increases with m since M≥1+E. For (6) the other pairs cost at most B times the sum of their heavier masses, which is at most 3+d+k−M.

When d>0, inequalities (1), (2), (5), (6), B≥0, M>1+2d and 0<k≤1−d are inconsistent. The [exact real-arithmetic calculation](check_lower_half.smt2) checks precisely that polynomial system. It multiplies (5) and (6) by k, writes kB and kE without divisions, and uses the two cases of the positive part in E. Run `z3 check_lower_half.smt2`; the result is `unsat`. No floating-point estimates enter this elimination.

At d=0, 0<k≤1, the last step is elementary. Here E=0. Equation (4) with n_j≥0 gives M≤1+r≤1+k, and (5) becomes (M−1)²≥k. Thus k≤k², forcing k=1 and M=2. Then r=1, q=0 and s=2, so the entire lighter mass belongs to that one balanced pair. H has mass two (with all one-sided pairs treated as isolated). The completed graph consists of five equal classes forming a five-cycle.

The case d=k=0 has |A|=4, H empty, and all pairs balanced. The [exact-half result](ONE_SIDED_HALF.md) identifies the uniform Petersen blow-up as its only equality graph. For either template, removing any positive edge mass makes the minimum strictly smaller: by edge transitivity, each rectangle occurs with positive selection at both ends in some optimal half. Both uniform templates have minimum two and admit the required independent set. For the cycle use two nonconsecutive classes; for Petersen use a four-vertex star in its disjoint-pairs representation.

## Mean deficits and rounding back to graphs

Consider a hypothetical sequence of counterexamples with mean normalized deficit tending to zero. Mark A and its complement as two probability spaces of their own, giving them equal auxiliary mass for cut compactness; then restore their actual masses in all half costs. Pass to a subsequence on which the true part proportions converge. In this aligned marked limit the crossing degree functions converge in L¹ (the discrepancy of their integrals on any measurable subset is bounded by the rectangular cut norm). Consequently almost every outside column has degree at least half in the A probability space. The limiting kernel is triangle-free in the auxiliary space by triangle counting. Every limiting fractional half costs at least two in the true normalization, by continuity of bounded profile costs under cut convergence and correction of vanishing mass discrepancies. This also covers limiting A mass zero, as the auxiliary part is retained. [Marked limit details](ONE_SIDED_HALF.md)

Replace the kernel by its support indicator, which only increases half costs. The positive-support triangle integral still vanishes. For almost every adjacent outside pair its A columns must be complementary sets of measure exactly one half. In the separable space of measurable sets modulo null sets, only countably many column types have positive mass. Nonatomic types, and types without a positive complementary partner, carry no outside edge mass by Fubini. They can all be treated as H. Complete the permitted rectangles as above. The bound on independent mass used in the proof also holds here: an independent set of mass strictly above four in this completion gives such a set in the limiting kernel. In the finite approximations its induced edge cost is o(1), so rounding its membership to a vertex set (independent random assignment with the indicated vertex fractions suffices) and deleting o(n²) edges makes it independent. The completion bound would then give a strict limiting gap. The same conclusion follows by sampling the graphon. The argument with sign pairs therefore applies, including countably many pairs, since all sums converge and the sign averages have the same expectations. A positive supremum of pair masses is attained for a summable family. At limiting A mass zero the outside heavier-side union already contains a half.

It follows that the completed limit is a uniform Petersen or five-cycle blow-up. Since every allowed rectangle is exposed by an optimal half, the original kernel equals the same zero-one template. The finite graphs therefore differ by o(n²) edits from blow-ups with class masses tending to the uniform ones. This last passage follows by summing the absolute discrepancies over the finitely many constant rectangles and rounding any split vertex labels, as in the [three-set proof](THREE_LARGE_INDEPENDENT_SETS.md). Near the five-cycle limit the unordered edge count divided by n² tends to 1/5, so the dense sparse-half theorem applies. Near the Petersen limit the Petersen approximation theorem applies directly. Both contradict the counterexample assumption. [Norin and Yepremyan, Theorems 1.2 and 6.3](https://arxiv.org/pdf/1311.5818)
