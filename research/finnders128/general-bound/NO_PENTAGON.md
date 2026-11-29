# A half with at most n²/64 edges when a maximum-degree vertex lies on no five-cycle

Let G be triangle-free and let v be a maximum-degree vertex. If no five-cycle contains v, then G has a set of floor(n/2) vertices spanning at most n²/64 edges. In particular this holds for all graphs of odd girth at least seven, including graphs with four-cycles. More precisely, writing d=deg(v)/n, the normalized bound is d(1/2−d)/4 for d ≤ 1/2. For d ≥ 1/2 an independent half exists. The same argument works for arbitrary vertex weights of total mass one when v maximizes weighted open-neighborhood mass.

## Proof

Let A be the neighbors of v, let B consist of v and the vertices at distance two from it, and let R be all remaining vertices. A is independent. B is independent too. An edge xy between distance-two vertices, together with respective neighbors a,b of v, gives the five-cycle v,a,x,y,b,v. The intermediates are distinct because the graph has no triangle. There are no edges between A and R.

If A or B has mass at least 1/2, it contains an independent half. Otherwise write h=1/2−d, j=1/2−w(B), and r=w(R)=h+j. Write t for the edge mass within R and s for the edge mass between B and R. Summing weighted degrees on R gives 2t+s ≤ dr.

Consider two fractional halves. The first takes all of A and a fraction h/r of each vertex in R. The second takes all of B and a fraction j/r of each vertex in R. Their respective edge masses are

    F = (h/r)² t,
    L = (j/r)² t + (j/r)s ≤ jd − j(2h+j)t/r².

Average the first cost with probability 1−h²/r² and the second with probability h²/r². The terms involving t cancel because h²+j(2h+j)=r². Thus the cheaper half has edge mass at most

    d j h²/(h+j)² ≤ dh/4 ≤ 1/64.

The first inequality uses (h−j)² ≥ 0. The last uses d+h=1/2. For uniform vertex weights, two fractional coordinates can transfer mass until one reaches a bound without increasing edge cost, by concavity along each transfer. This yields a half of floor(n/2) vertices on discarding the sole remaining fraction if n is odd.

## Where the argument loses information for general triangle-free graphs

If v lies on five-cycles and w(B)<1/2, the same argument gives the sharper local formula

    β ≤ [h²/(h+j)²] [d j + Q(B)],

where Q(B) is the edge mass inside B. Every edge counted in Q(B) supplies at least one five-cycle through v. If w(B)≥1/2, taking a constant fraction of B gives β ≤ Q(B)/(4w(B)²). In particular, for a counterexample to 1/50 and w(B)<1/2, one must have Q(B) > (1/50−1/64)(h+j)²/h² = (7/1600)(h+j)²/h². These are necessary inequalities for the original graph, without any extremality assumption.

For comparison, the proposed stronger coefficient for graphs of odd girth at least seven is 1/98. Balanced blow-ups of C₇ attain that value. [Bedenknecht, Mota, Reiher and Schacht, Theorem 1.4 and the question following it](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

## Improving the bound to 1/70 throughout the class of odd girth at least seven

For this whole-graph class the coefficient 1/64 was already recorded in the literature. [Luis Eduardo Zambrano Fernández, Theorem 1.3](https://teses.usp.br/teses/disponiveis/45/45134/tde-15032019-114236/publico/teseZambrano.pdf)

Suppose the whole graph has no odd cycle of length three or five. The preceding 1/64 result then applies inside R as well. If d ≤ 4/35, taking half of every capacity costs at most d/8 ≤ 1/70. Thus assume h ≤ 27/70. If j ≥ h, select all of A and rescale a sparse half of R to mass h. The cost is at most h²/16 ≤ 1/70.

For j < h let x=j/h, let z be a sparse half of R of cost at most r²/64, and put c=(h−j)/r. In addition to all of A, take the profile (1−c)z+c w_R. Its mass on R is h. Expanding the quadratic and using ∑ᵢ zᵢD_R(i) ≤ dr/2 gives the upper bound

    M ≤ 4j²/64 + d j(h−j)/r + ((h−j)/r)² t.

Average M with the earlier B-based half L, giving L probability (1−x)²/(1+2x²). Again the coefficient of t vanishes. Together with the original pair of profiles, this proves that β is at most the smaller of

    d h x/(1+x)²,
    h² x³(2+x)/[16(1+2x²)] + d h x(1−x)(1+2x)/[(1+x)(1+2x²)].

With d=1/2−h this minimum is ≤ 1/70 on 0≤h≤27/70, 0≤x≤1. The accompanying standard-library checker covers the rectangle by 137 exact rational subrectangles. It bounds h(1/2−h) by its value at the point closest to 1/4, uses monotonicity of x/(1+x)² on [0,1], and bounds the nonnegative factors in the second expression by their interval endpoints. Run python3 check_no_pentagon.py to reproduce the scalar inequality.

## A choice of the second set in a general triangle-free graph

More generally keep A=N(v), choose any B disjoint from A with mass below 1/2, and put R=V∖(A∪B). Let p be the edge mass between A and R, and keep h,j,r as above. Without any restriction on five-cycles the same two halves prove

    β ≤ [d h² j + h² Q(B) + h j p]/(h+j)².

Indeed F increases by (h/r)p, L increases by Q(B), and the degree sum now gives s+2t ≤ dr−p. With the same mixing probabilities, the net coefficient of p is hj/r². One can choose B independent to remove Q(B), or choose the whole second neighborhood to remove p. On the uniform five-cycle, take B to consist of v and one distance-two vertex. Then d=2/5, h=j=1/10, Q(B)=0, and p=1/25. On the uniform Petersen graph represent vertices as pairs from a five-element set, and use for B the four pairs containing a fixed element of v. Then d=3/10, h=1/5, j=1/10, Q(B)=0 and p=3/100. In each instance the displayed bound gives exactly 1/50.

## A third distance layer gives 1/90 at odd girth at least nine

Let the graph also exclude seven-cycles. The union C of the first and third distance layers from v is independent. An edge inside C would give a closed odd walk of length at most seven by joining its endpoints to v along shortest paths. Every odd closed walk contains an odd cycle no longer than itself. Every edge out of B goes to C. Thus the original two-profile argument can be applied with B as its first independent set and C as its second. Its degree-sum bound still uses the original maximum degree d. If either set has mass at least one half take an independent half. Otherwise it yields the additional bound β ≤ d(1/2−w(B))/4 = dhx/4.

Apply the preceding sparse-half interpolation inside R with 1/70 in place of 1/64. For d ≤ 8/90 the constant half profile already costs at most 1/90. Otherwise h ≤ 1/2−8/90, and when j≥h the rescaling bound is 4h²/70 ≤ 1/90. For x=j/h<1 use the same two scalar bounds with the coefficient 1/16 replaced by 4/70 in the second, together with the additional bound dhx/4. The checker covers the remaining parameter rectangle in 101 rational subrectangles. This establishes β ≤ 1/90 for all weights at odd girth at least nine.
