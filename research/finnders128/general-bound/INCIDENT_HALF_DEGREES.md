# Testing the half-neighborhood condition at endpoints of outside edges

Let G be a finite triangle-free graph, and put A∪Y=V(G) with both parts nonempty. For v∈Y define p(v)=deg_A(v)/|A| and w(v)=deg_Y(v)/|Y|. Write a=|A|/n and e_A=e(G[A])/n². There is an absolute ε>0 for each of the following implications.

* At every cut size, e_A + E_Y[w(v)(1/2−p(v))₊] ≤ ε guarantees a floor-sized half with at most n²/50 edges.
* If a≥2/5−ε, then e_A + E_Y[w(v)(p(v)−1/2)₊] ≤ ε also guarantees that bound.

The second test permits both a positive fraction of vertices seeing much less than half of A and a positive fraction seeing much more. It controls the outside edges incident to vertices above half. Neither test requires A to be a maximum independent set. The tolerances are existential.

## A lower degree condition only on outside edges

Use the marked limit construction of the [lower half-neighborhood theorem](LOWER_HALF_NEIGHBORHOODS.md), looking for a sequence of counterexamples with error tending to zero. The degree functions into both marked parts converge in L¹ after alignment, so expectations of the indicated bounded products converge. When the limiting A mass is positive it is independent in the limiting kernel, as e_A→0. At zero mass it can be made independent with no change to actual costs. A limiting mass exceeding 2/5 already gives a strict saving by completion after deleting the vanishing internal A cost.

In the first test, almost every outside vertex of positive outside degree has crossing degree at least half of A. This statement refers to the original limiting kernel before replacing it by its support. Taking the support preserves the lower bound at every such vertex and preserves the outside isolated region. Adjacent outside vertices then have complementary binary half-neighborhoods. All other vertices isolated in Y can be completed to full adjacency into A, irrespective of their original degrees. This is precisely the structural supergraph treated in the lower half-neighborhood proof. The same rigidity and stability argument proves the first assertion, including the case of a vanishing core.

## The opposite condition near two fifths

In a putative counterexample sequence to the second test the limiting independent mass a must equal 2/5. Use global masses of total one below. Almost every outside vertex of positive outside degree has crossing degree at most a/2 in the original kernel. For any outside edge, the supports of its endpoint columns in A are disjoint; the columns need not yet be binary. Here it is important to preserve their integrals. Retain the original crossing kernel on the active outside vertices, complete the isolated outside vertices to full adjacency into A, and keep the original outside kernel. The resulting kernel W is triangle-free and has minimum half cost at least 1/50. Its independence ratio is at most 2/5: a larger independent mass would give a strict saving by the completion bound. Hence almost all degrees in W are at most a, since each support neighborhood is independent. These graphon applications of the finite completion bound follow by sampling W, or by the cut-limit transfer described in the preceding proof.

We give the counting argument for a possibly fractional crossing kernel. Let h(v)=∫_A W(x,v)dx and b(v)=∫_Y W(v,u)du. Put y=1/2−a=1/10 and δ(v)=a/2−h(v). For each x∈A let f_x(v)=1−W(x,v) on Y and F_x=∫_Y f_x. We have F_x≥1−2a=2y. Take A in full and select outside with fractions y f_x/F_x. Average the costs with the root x weighted proportionally to F_x.

The linear saving from the reference cost ay/2, before dividing by ∫_A F_x, is y∫_Y δ(v)(a−h(v))dv. Since y/F_x≤1/2, the internal outside cost under the same normalization is at most

    (y/2) ∫_{unordered uv in Y} W(u,v) [a−h(u)−h(v)] du dv
    = (y/2) ∫_Y δ(v)b(v)dv.

Here the unordered integral takes half of the ordered one. For almost every pair with W(u,v)>0, the A supports are disjoint by triangle-freeness. Thus ∫_A f_x(u)f_x(v)dx equals a−h(u)−h(v), which justifies the identity also for fractional kernels. Consequently the expected saving is at least a positive common factor times

    ∫_Y δ(v)[a−h(v)−b(v)/2]dv.

Every completed isolated vertex has h=a and b=0, so it contributes zero. On the active region h≤a/2, δ≥0 and b≤a−h. The bracket is therefore at least (a−h)/2≥a/4. Any positive integral of the deficit on the active region would give a strict saving below 1/50. Thus h=a/2 almost everywhere on that region. Passing to the support now only increases crossing degrees. We are in the lower half-neighborhood case already proved, and its five-cycle/Petersen stability excludes the sequence. This weighted-root identity extends the [finite degree-deviation calculation](COMPLETION_DEVIATIONS.md).

In particular any hypothetical counterexample sequence with an independent set of mass tending to 2/5 must retain a positive lower bound on E_Y[w(p−1/2)₊]. Equivalently, after passing far enough along the sequence, a positive proportion of all ordered Y-pairs are edges with one endpoint seeing more than (1/2+c)|A|, for some fixed c>0. Its partner on such an edge necessarily sees at most (1/2−c)|A|, since their A-neighborhoods are disjoint.
