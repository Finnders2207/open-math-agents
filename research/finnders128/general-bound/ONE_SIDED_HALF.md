# Sparse halves from one-sided degrees into an independent set

Let A be a nonempty independent set in a finite triangle-free graph G. If every vertex outside A has exactly |A|/2 neighbors in A, then some floor(n/2) vertices span at most n²/50 edges. The vertices of A can have different degrees, and there is no balance or size requirement on the components outside A. Equality forces a uniform Petersen blow-up. There is also an absolute ε>0 for which the same sparse-half conclusion holds whenever the mean absolute deviation of the outside vertices' relative degrees into A from 1/2 is at most ε.

Use normalized vertex masses of total one and unordered edge counts in units of n². A fractional half has mass exactly 1/2, with a fraction between zero and one at each vertex. Rounding two fractional coordinates at a time, and dropping any remaining partial vertex, gives the floor-sized conclusion. Write a for the mass of A. If a≥1/2 an independent half suffices. For 2/5≤a<1/2, taking a maximum independent set and using the [completion bound](INDEPENDENT_COMPLETION.md) gives cost at most a(1/2−a)/2, strictly below 1/50 if a>2/5.

## The unequal pairs

For each outside vertex record its neighborhood in A. Two adjacent vertices have disjoint neighborhoods there, so these neighborhoods are complementary. Group outside vertices by their recorded subsets and pair each class with its complement, allowing an empty side. Each class is independent and there are no edges between distinct pairs. Each side of a pair has exactly half of A available as nonneighbors, and these two eligible halves of A are complementary (use the recorded subset and its complement also for an empty side).

Assume 0<a≤2/5. The following stronger upper bound holds:

    T = a(1−a)/12.

Write M_i≥l_i for the masses of the two sides of pair i, d_i=M_i−l_i, d=Σd_i, t=(1−a)/2 and L=ΣM_i=t+d/2. The union of all heavier sides is independent. If L≥1/2 we are done. Otherwise k=1/2−L=(a−d)/2>0. Let i be a pair of largest heavier-side mass M. Start with the heavier sides and add k from the lighter sides. Only within-pair edges can occur, giving cost at most kM. The total lighter mass is sufficient because the whole outside has mass 1−a≥1/2.

**If d_i≥d/2**, put e=d_i−d/2≥0. Take the whole heavier side of i. In every other pair take a uniformly random side, truncated to its lighter-side mass. The selected outside mass is M+Σ_(j≠i)l_j=t+e. Add a/2−e from the half of A missing the chosen side of i. This amount is feasible since e≤d/2<a/2. Each added core vertex has expected neighbor mass at most Σ_(j≠i)l_j/2. This uses the complementary neighborhoods in each pair. Thus the cost is at most

    (a/2−e)(t−M+e)/2.

When M≤t/3 the first construction gives kM≤at/6=T. When M>t/3 the last bound is at most (a/2−e)(2t/3+e)/2≤at/6, since a/2≤2t/3. For a=2/5 and d>0 at least one of these bounds is strict.

**If d_i≤d/2**, fix all the other pairs on their heavier sides. Depending on the choice at i, the required core mass is k or k+d_i, both at most a/2. In each case take that mass uniformly from the core half missing the chosen side. Let g and h be the respective mean neighbor masses into all the other selected sides, averaged within the two eligible core halves. These halves partition A into equal parts. Each selected outside vertex sees half of A, so g+h=L−M. The cheaper choice costs at most

    min(kg,(k+d_i)h) ≤ k(k+d_i)(L−M)/(2k+d_i)
                     ≤ (a−d/2)(L−M)/4.

The first inequality follows by intersecting the two affine costs as g varies. The second uses the arithmetic mean bound on the harmonic mean and d_i≤d/2. If kM≤T we are done. Otherwise M>T/k and it suffices that T≥(a−d/2)(L−T/k)/4. Multiplying this difference by 48(a−d) gives

    d [ 4a−10a² + (12a−3)d − 3d² ].

The bracket is concave in d on [0,a]. Its endpoint values are 2a(2−5a) and a(1−a), both nonnegative. It is positive for 0<d<a. At a=2/5 and d>0 the estimate is therefore strict, including the transition kM=T (where the second choice already gives strict improvement).

Since T≤1/50 for a≤2/5, this finishes the finite inequality. Equality requires a=2/5 and d=0. The balanced-component proof then forces exactly three pairs and the uniform Petersen blow-up. That proof permits missing edges inside pairs. Conversely the ordinary Petersen graph and its uniform blow-ups attain the bound. [Balanced-component equality proof](BIPARTITE_COMPONENTS_HALF.md)

## Stability under mean degree errors

Use a marked graphon limit, treating A and its complement Y as probability spaces of their own. The requisite marked compactness and near-Petersen transfer are detailed in the [earlier two-sided argument](APPROX_HALF_BIREGULAR.md). For clarity, the one-sided limiting argument is given here.

If the assertion about ε failed, take triangle-free counterexamples with mean deviation tending to zero. Take a subsequence along which a converges and the two-part graphons converge in marked cut distance, giving each part fixed auxiliary mass 1/2. The crossing kernel W then has integral exactly 1/2 on A at almost every y in Y, because the L¹ difference of degree functions is bounded by twice the cut norm with the corresponding probability measures. The kernel inside A is zero and the triangle integrals vanish by counting convergence. Every limiting half in the actual part masses has cost at least 1/50: transport a cheaper profile in the aligned representations, correct a vanishing mass discrepancy, and round on the finite graphs. At a limiting mass greater than 2/5 the finite completion bound already precludes a counterexample, so the limit a is at most 2/5.

For almost every pair yz carrying internal edge weight, W(·,y) and W(·,z) have disjoint positive supports in A. Their integrals are both 1/2. Hence they are binary and complementary almost everywhere. In the separable space L²(A), group binary columns up to complementation and take the countably many types of positive measure. Outside these atoms, two independent columns almost surely do not form a complementary binary pair; this follows by integrating the singleton masses of their types. Internal edges therefore have zero mass except within the atom pairs. The remaining region is isolated in Y, though its crossing kernel may be nonbinary. Measurability of the column map follows by approximation by finite rectangular step functions.

Treat the remaining region as arbitrarily small one-sided pieces with empty partners. The heavy-side union is independent, as is the light-side union. The estimate kM still holds. For a>0 only a pair with M>t/3 is needed as an anchor when this estimate has not already proved T: the added pieces can be chosen smaller than t/3. Every such anchor is a genuine binary atom with eligible complementary core halves. In the first anchor construction the added pieces contribute zero truncated mass. In the second, only their integral 1/2 on A is needed for g+h. Thus the entire finite bound applies. If a=0 the heavier-side union alone has mass at least 1/2 and is independent. Equality at 1/50 forces a=2/5 and d=0, so the one-sided remainder has zero mass and the balanced equality argument applies. Its scalar estimates and cube calculation depend only on class masses. Positive missing edge mass on a Petersen rectangle gives a strict gain by selecting an optimal five-set containing that edge. The only possible limit is therefore the uniform Petersen blow-up.

Cut convergence to this ten-class zero-one kernel gives edit convergence and class sizes n/10+o(n). On each rectangle the difference has one sign. If the aligned partition splits vertex intervals, independent assignment of a label according to interval fractions gives o(n²) expected edit errors and o(n) size errors, as in the two-sided transfer. The triangle-free sequence must eventually have sparse halves by the near-Petersen theorem, a contradiction. The tolerance proved in this way is existential. [Norin–Yepremyan, Definition 4.1 and Theorem 6.3](https://arxiv.org/pdf/1311.5818)
