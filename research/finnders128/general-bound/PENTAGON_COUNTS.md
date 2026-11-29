# Five-cycle counts forced by a sparse-half counterexample

Suppose G is triangle-free on n vertices and every set of floor(n/2) vertices spans more than n²/50 edges. Then all of the following hold.

* Every maximum-degree vertex belongs to more than n⁴/48,200 distinct five-cycles.
* The graph contains more than n⁵/6,000,000 distinct five-cycles. For regular graphs the first statement gives more than n⁵/241,000 by counting each cycle five times.
* Every set meeting all five-cycles has more than n/23 vertices. Consequently there is a collection of more than n/115 vertex-disjoint five-cycles.

A five-cycle here is unordered and unoriented. The first two estimates bound actual counts even when cycles share vertices or edges. The proofs below also give an n⁵/8,000,000 global estimate using only elementary inequalities.

## A weighted rooted estimate

Use nonnegative vertex weights w of sum one. Write Q(z) for the sum of zᵢzⱼ over unordered edges and β for the minimum of Q over 0≤z≤w of mass 1/2. For a maximum weighted degree vertex v let A=N(v), d=w(A). A is independent, so assume d<1/2. For x outside A write cₓ=w(A∩N(x)). The rooted count P is the sum of wₓwᵧ cₓcᵧ over all unordered edges xy outside A. For such an edge the two sets of common neighbors with v are disjoint by triangle-freeness. Choosing one point from each gives the unique five-cycle with middle edge xy and those intermediates. Edges incident to v outside A do not occur. Thus P is the sum over five-cycles through v of the product of the four weights away from v.

Fix s>0. Put a fraction fₓ=min(cₓ/s,1) of each class outside A into B, and the rest into R. Splitting a class into identical independent copies preserves weighted halves by summing the chosen masses. Write b=w(B), r=w(R), and p for the edge mass from A to R. Then

    Q(B) ≤ P/s²,
    p = s∑ₓ wₓ fₓ(1−fₓ) ≤ s b(1−b/(1−d)) ≤ s(1−d)/4.

The identity holds also when fₓ=1. The first inequality for p is weighted Cauchy–Schwarz over the complement of A.

If b≥1/2, a scaled copy of B gives β≤P/s². Otherwise put h=1/2−d, j=1/2−b and u=h/(h+j). The [two-half inequality for arbitrary B](NO_PENTAGON.md) yields

    β ≤ u(1−u)(dh+p) + u² Q(B)
      ≤ K u(1−u) + u² P/s²,
    K = 1/16 + 3s/16 + s²/64.

Here K bounds d(1/2−d)+s(1−d)/4 by completing the square in d. For 2T≤K≤4T define L(T,s)=s² K(1−K/(4T)). If P≤L(T,s), the last quadratic is at most Ku−K²u²/(4T)≤T. The case b≥1/2 also gives β≤T since K(1−K/(4T))≤T. Thus **β>T implies P>L(T,s)**. Using T=1/50, s=1/16 gives L=2851431/137438953472>1/48200. Uniform weights give the claimed rooted count.

## Extending a half after vertex deletion

Suppose vertices of total mass m<1 are deleted. Under the remaining weights renormalized to one let β′ be the sparse-half value. In the original mass units a minimizing profile z then has mass (1−m)/2 and cost (1−m)²β′. Restore a half by taking (1−t)z+tw with t=m/(1+m). If the original maximum degree is at most D, then ∑ᵢ zᵢD_w(i)≤D(1−m)/2 and Q(w)≤D/2. Expansion gives

    β ≤ [(1−m)² β′ + Dm/2]/(1+m)².

In particular if β>T, then β′ > T − (D/2−4T)m/(1−m)². The right side decreases with m whenever D/2>4T.

If β>1/50, necessarily D<1/2 by independence of each neighborhood. In fact D<2/5 by Razborov's independent-set theorem, which applies whenever an independent set has mass at least 2/5. For weights this follows by even rational blow-ups, continuity, and approximation within the rational half-space defined by the independent set. [Razborov, Theorem 3.6](https://people.cs.uchicago.edu/~razborov/files/halves.pdf)

## Counting cycles by their first removed vertex

Start with uniform weights and repeatedly delete a vertex of maximum degree in the current graph. After removing a fraction m, the displayed lower bound on β′ applies with T=1/50. Partition [0,1/32] into k equal strips of width h. At the right endpoint M of a strip put

    T_M = 1/50 − (D/2−4/50)M/(1−M)².

If T_M>1/64, put s_M=14(T_M−1/64). For every deletion in this strip, the rooted lemma on the remaining graph gives more than (1−M)⁴ n⁴ L(T_M,s_M) five-cycles through the deleted vertex. Each such cycle is counted exactly once, on its first deletion. Hence summing h(1−M)⁴ L(T_M,s_M) over the retained strips gives a lower bound on the total cycle count divided by n⁵.

Integral strip sizes can be enforced by a uniform blow-up. A five-cycle in the blow-up projects to a simple five-cycle of the original graph, because a nonsimple closed walk of length five in a simple graph would force a triangle. Thus the normalized count and weighted half value are unchanged. In a uniform unweighted graph, pairwise transfers round a fractional half without increasing cost, since the cost is concave along every transfer. Discard the remaining fractional vertex for odd order. An ordinary counterexample therefore also has β>1/50.

For D=1/2 and k=128 the sum exceeds 1/8,000,000. For D=2/5 and k=64 it exceeds 1/6,000,000. The [rational checker](check_pentagon_count.py) verifies all scalar hypotheses and both sums, and checks the rooted multiplicities on the five-cycle and Petersen graph.

## A vertex set meeting all five-cycles

After deleting a set meeting every five-cycle the remaining graph has odd girth at least seven, so β′≤1/70 by [the odd-girth bound](NO_PENTAGON.md). For a counterexample use D=2/5. The extension bound with β′ replaced by 1/70 increases on 0≤m≤1/23, since it equals 1/70+(1/5−4/70)m/(1+m)². At m=1/23 its value is 403/20160<1/50. This excludes such a deletion set. The union of any inclusion-maximal collection of vertex-disjoint five-cycles meets every five-cycle, proving the packing claim.
