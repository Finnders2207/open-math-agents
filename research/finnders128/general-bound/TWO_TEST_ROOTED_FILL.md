# Using internal edges to complete two crossing neighborhoods

Consider the two one-sided directions in the [three-test note](THREE_POSITIVE_TESTS.md). Each of their four Venn regions has mass u=x/4, where x=|X|/n. They are the common neighborhood A, the two differences B,C, and the region D in neither. The outside set Y is independent. Write Y₀ for its class that sees A and C, and Y₁ for its class that sees A and B. Put r=1/2−2u, so |Y|=2r. All masses in this note are normalized by n and edge costs by n². We use fractional halves and the rounding argument in the three-test note.

**If the two Y classes have equal size and B is complete to C, the conjectured n²/50 bound holds for every x.** In the former open interval 73/100<x<4/5, the stronger upper bound is u(1/2−u)/3. The balanced blow-up of the five-cycle attains 1/50 at x=4/5 in this family.

## Two halves using the same region of D

Suppose 2/3≤x≤4/5, so u/2≤r≤u. First take both Y classes to have mass r. Choose any S inside D of mass u/2, allowing uniform fractional weights if required. Write e for its internal edge mass and m for its edge mass to B. There is no restriction on its edges to A or C. We prove

    β ≤ u(u+r)/3 + m.                                             (1)

For the first half take B, S, all of Y₀, and mass u/2 from Y₁. Only the edges in S, its edges to B, and the B–Y₁ rectangle contribute. Thus β≤u²/2+e+m.

For the second half start with A, B and all of Y₀. Its cost is ur. For a root v sampled in S with its normalized selection weight, write W=S∩N(v), retaining the weights of S. Replace mass |W| of Y₀ by W. This fits since |W|≤u/2≤r. The set W is independent and has no neighbor in Y. For each w in W the saving per unit mass is u−d_A(w)−d_B(w), where d denotes global neighbor mass in the indicated set. Savings may be negative for individual roots.

Every edge wz of S has d_A(w)+d_A(z)≤u because its endpoints have disjoint neighborhoods in A. Summing the two ordered contributions over this edge therefore gives at least u before the B-degree deductions. The latter sum over all edges is at most (u/2)m: each vertex has S-degree at most u/2. Dividing by the root mass u/2 gives expected savings at least 2e−m. Consequently β≤ur−2e+m. Taking twice the first bound plus the second and dividing by three cancels e and gives (1).

In particular we may minimize m over both choices B,C and over all S of mass u/2. For either choice the minimizing S consists of vertices of D with the smallest degrees into that class, with fractional selection at the cutoff.

When B is complete to C, each d in D misses all of B or all of C, since a neighbor in each would form a triangle. One side thus has nonneighbors of mass at least u/2 in D. Taking S there gives m=0. The expression u(u+r)/3=u(1/2−u)/3 increases up to u=1/5 in this interval, where it equals 1/50. The [earlier two-direction bounds](THREE_POSITIVE_TESTS.md) supply the other cut sizes.

For equality at the endpoint, take the uniform five-cycle blow-up with class masses 1/5. Label the cycle 0,1,2,3,4. Take Y to consist of half of class 0 and half of class 2. Its two classes have equal mass and their three occupied Venn regions in X are the whole classes 1,4,3. The differences 4 and 3 are complete to each other. To check the half cost, selections of mass 5/2 in units of one class can be rounded at the class level to two full classes and half a third. If the two full classes are nonadjacent, each remaining class is adjacent to at least one of them. The minimum unordered cost is therefore (1/2)/25, attained at classes 0,2 and half of class 4.

## Unequal outside masses and missing edges

Let δ be the absolute difference between the mass of Y₀ and r. The same two constructions give the general upper bound

    β ≤ u(1/2−u)/3 + m + uδ.                                    (2)

Indeed a construction using balanced Y capacities can transfer its excess selection, at most δ, to the other Y class at the actual capacities. The total selected Y mass is unchanged, all selected Y vertices see exactly the same selected mass of A, and their costs into B and C differ by at most u per unit transferred. This only involves Y classes having both specified neighborhoods in the original graph.

Write ρ for the B–C edge density. For each vertex of D, its B- and C-neighborhoods span an empty rectangle. The product of their relative masses within B and C is at most 1−ρ. Assign the vertex to a side on which its relative degree is at most √(1−ρ). One side receives at least half of D, so there is a choice with m≤(u²/2)√(1−ρ). In particular equality of the outside masses and completeness of the rectangle can both be relaxed whenever

    uδ + (u²/2)√(1−ρ) ≤ 1/50 − u(1/2−u)/3.

For an orientation with |Y₀|=r+δ, |Y₁|≥u/2 and low-degree S on the B side, an even stronger form is β≤u(u+r)/3−2uδ/3+m. The first construction then uses all of Y₀ and pays for only (u/2−δ)₊ of Y₁. Here δ≤u/2 is required for the stated expression. In the second construction use exactly r of Y₀ before the replacement. Both constructions have the same mass as before.

## A root test when vertices of D see much of A and B

Here no completeness or balance condition is imposed. Choose the labels so that |Y₀|≥r. Let P be any nonempty subset of D of global mass h u. Use probability measure within P, let K be its unordered internal edge mass in this measure, and put

    t(v)=2−[d_A(v)+d_B(v)]/u,     d=E_P t(v),
    k=r/u,     θ=1/(50u²),       L=(k−θ)/h.

Assume k>θ; otherwise A, B and mass r from Y₀ suffice. Take a real a with 1/3≤a<θ/k and assume d≤(1+a)/2. If the graph violates the desired bound, then with q₀=2d/(1+a) we necessarily have

    K ≤ max{ L[1+d/(1−a)], L(1−q₀)+q₀²/4 }.                    (3)

To prove this, if t(v)<a, every neighbor w of v has t(w)≥2−t(v) by triangle-freeness in A and B. Replace mass from the starting Y₀ selection by neighbors of v in P, up to mass r. These replacements are independent, and each saves at least u[1−t(v)] per unit mass. Since (1−a)k>k−θ, if the degree in P saturated the fill capacity we would already succeed. Failure therefore bounds the relative P-degree of v by L/[1−t(v)].

Put H={v:t(v)≥a}, let q be its relative mass, and let m be the integral of t outside H. The mass of edges meeting the complement of H is at most L[1−q+m/(1−a)], using 1/(1−t)≤1+t/(1−a) for 0≤t≤a. The edges inside H have mass at most q²/4 by Mantel. Also each such edge vw satisfies (t(v)−a)+(t(w)−a)≥2(1−a), while every internal degree is at most q. Thus their edge mass is at most q(d−m−aq)/[2(1−a)].

Here are the details of maximizing these upper bounds. When q≤2L, use the last internal bound solely to charge (d−m−aq) at rate at most L/(1−a), giving the first term of (3). For q≥2L the sum of the external bound and the smaller internal bound is maximized in m where the internal bounds meet if their intersection m*=d−q(1+a)/2 is nonnegative, or at m=0 otherwise. Extending the feasible range of m to all nonnegative reals only increases this upper bound. For 2L≤q≤q₀ it is

    L[1−q+(d−q(1+a)/2)/(1−a)] + q²/4.

This is convex in q, and its values at 2L and q₀ are bounded by the two terms of (3), respectively. For q≥max(q₀,2L) the bound is L(1−q)+q(d−aq)/[2(1−a)]. It decreases for q≥q₀ since its derivative at q₀ is −L+d(1−3a)/[2(1−a)(1+a)]≤0. Its value at q₀ gives the second term. This proves (3).

For example take x=10/13, h=3/4, and suppose P sees on average at least 33u/20 vertices of A∪B in normalized mass. Then d≤7/20, k=3/5, θ=338/625 and L=148/1875. At a=1/3, both terms of (3) are less than 1/8 for 0≤d≤7/20 (the second is convex, so its endpoints suffice). Hence if K≥1/8, this configuration also satisfies the sparse-half conjecture, allowing arbitrary B–C edges and arbitrary Y class sizes with the stated orientation.

## Endpoint stability for arbitrary outside class sizes

There exists ε>0 such that every graph with the two one-sided directions and 4/5−ε≤x≤4/5 satisfies the target. Indeed the two independent neighborhoods have masses x/2 and overlap x/4. The [overlapping-independent-set theorem](TWO_LARGE_INDEPENDENT_SETS.md) applies as these tend to 2/5 and 1/5. It also identifies the uniform five-cycle blow-up as the only graph attaining fractional equality at x=4/5. The tolerance is existential.
