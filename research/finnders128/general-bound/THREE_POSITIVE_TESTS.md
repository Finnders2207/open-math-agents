# Sparse halves from three independent half-sets

Let a finite triangle-free graph have order n. Write x=|X|/n for a marked set of vertices, and measure subsets of X relative to X. Suppose X contains three independent sets of relative size 1/2, any two of which have intersection of relative size 1/4. The following conclusions allow arbitrary edges outside X.

* If x≥1341/2000, there is a half of the graph inside X with edge cost strictly below n²/50.
* Already at x≥2/3 this holds if the triple intersection has relative size at most 1/6. This condition can always be achieved if there is a fourth independent half-set satisfying the same pair intersections, or if the complement of one of the three independent sets is also independent.

Here a half is a fractional selection of mass n/2. Transferring mass between two fractional vertices until one is integral cannot increase the minimum edge cost, since the cost along the transfer is concave. Dropping any final fractional vertex gives floor(n/2) vertices. Edge masses below are unordered and normalized by n² unless measured within X.

For a cut whose crossing neighborhoods are half-sets and whose distinct noncomplementary neighborhoods intersect in a quarter of X, **exactly three directions suffice at all cut sizes, regardless of which complements occur**. The proofs of the four possible sign cases are given below.

## The three sets

Let A be the class in all three sets and D the class in none. Let B_i belong only to set i, and C_i belong to the other two sets but miss i. Writing e for the relative mass of A, inclusion-exclusion gives

    |A|=|B_i|=e,     |D|=|C_i|=d=1/4−e.

The union of A and the three C_i is independent since all pairs there share a set. Each B_i is independent and among these retained classes can have neighbors only in C_i. By the tripartite triangle-density theorem of Bondy, Shen, Thomassé and Thomassen, two of the B_i have edge density at most (√5−1)/2 < g=13/21. The case e=0 needs no application of the theorem. [Original paper, Section 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf)

Choose the core A and all three C_i. If it already has mass at least 1/(2x) within X, take a half from it. Otherwise fill from the cheaper pair of singleton classes, taking one first and thinning the second uniformly. For x≥2/3 the required additional relative mass is R=(2e−t)₊, where t=3/4−1/(2x), and R≤2e. This gives

    β ≤ x²[dR + g e (R−e)₊].                                     (1)

At x=2/3 this is at most (4/9)[e/2−(2−g)e²]. On [0,1/6] the polynomial increases, and its value at 1/6 is 34/1701 < 1/50. A construction valid at some x₀ also works for all x≥x₀: use the profile for relative mass 1/(2x₀) on the same graph on X, then multiply every selection by x₀/x. The factor in the normalized cost cancels exactly.

At x₀=1341/2000 we have t=23/5364. If e≤t, then R≤e and (1) is at most x₀² t/4 < 1/50. For e≥t the bracket in (1) equals

    −(2−g)e² + [1/2+(1−g)t]e − t/4.

Completing the square bounds the normalized half cost by 389724311/19488000000, strictly below 1/50. This proves the first threshold for every triple intersection.

To choose a triple among four sets, put S_i=+1 on set i and −1 elsewhere. The signs have mean zero and all pair products have mean zero. Conditional on S_1=−1, the product S_j S_k for j,k>1 has mean −E[S_1 S_j S_k]. The square of S_2+S_3+S_4 is at least one pointwise by parity. Taking its conditional expectation gives

    E[S_1 S_2 S_3] + E[S_1 S_2 S_4] + E[S_1 S_3 S_4] ≤ 1.

One triple product therefore has mean at most 1/3. Its triple intersection has mass (1+E[S_i S_j S_k])/8≤1/6. With a single independent complement one can instead reverse that sign if necessary, making the product mean nonpositive and the intersection at most 1/8.

## Exactly three one-sided crossing neighborhoods

Suppose every vertex of Y=V(G)∖X has as its neighborhood in X one of the three indicated sets, and all three occur. Then the sharp n²/50 target holds at **every** cut size. The pair intersections and the nonempty neighborhoods force Y to be independent. It supplies a half for x≤1/2. For x≥1341/2000 the preceding X construction applies.

Put b=1−x. When 1/2≤x≤2/3 choose all Y and a common fraction 4(x−1/2)/x of D and one B_i, using a uniformly random index i. This has mass exactly 1/2. Within X, D has edge mass at most d²/4 by Mantel's theorem, and its edges to B_i cost at most de. The expected crossing cost uses the fact that B_i sees only the ith class in Y. Hence

    β ≤ 16(x−1/2)²(d²/4+de) + 4b(x−1/2)e/3.

Both coefficients are increasing on this interval. At x=2/3 the bound is 1/144+7e/54−e²/3 ≤ 19/972 < 1/50.

In the short remaining interval 2/3≤x≤1341/2000 we may assume e≥1/6 by the X-only result. Now e≥d, and the edge mass inside D∪B_i is at most de. To see this, write h(v) for the relative degree from v∈D to B_i and δ(v)=e−h(v). For every internal edge uv of D we have δ(u)+δ(v)≥e, since the endpoints have disjoint neighborhoods in B_i. Summing with X weights shows that e times the edge mass inside D is at most d times the missing edge mass between D and B_i. This proves the bound, including d=0.

Take all Y, all D and one full B_i, then add mass z=3x/4−1/2 uniformly from a second B_j. This is feasible since z≤23/8000 and xe≥1/9. Average over the six ordered distinct pairs (i,j). The mean density between B_i and B_j is at most 2/3, because a transversal of the three B classes spans at most two edges. The resulting cost is at most

    x²de + xbe/3 + z[b/3 + x(d+2e/3)].

The first two terms equal (xe)(x/4+b/3−xe), at most (x/4+b/3)²/4≤25/1296. The last bracket is 1/3−x/12−xe/3≤13/54 using x≥2/3 and e≥1/6. The resulting margin below 1/50 is at least 23/1296000. This covers the full interval.

## Additional consequences for crossing neighborhoods

In the following, all crossing neighborhoods have relative size 1/2 in X, and two from distinct directions intersect in relative size 1/4. A direction comprises a set and its complement. Call it genuine when both occur.

With exactly one direction the target holds at all sizes. The case of two realized signs is in the [complementary-neighborhood theorem](ORTHOGONAL_NEIGHBORHOODS.md). For one realized sign, let F denote its complement in X. Both Y and X∖F are independent. If x≤3/5 or x≥4/5, one has independent mass at least 2/5, giving the target by [independent-set completion](INDEPENDENT_COMPLETION.md). For the intermediate sizes take all Y and the required x−1/2 from F, which is anticomplete to Y. This requires at most three quarters of F. In any triangle-free graph a fractional three quarters has edge mass at most 1/8 in its own normalization. Indeed for ordered density p≤4/9 uniform thinning gives at most (3/4)² p/2≤1/8. For p≥4/9 apply the [neighborhood-removal lemma](RESULT.md) with omission 1/4, whose cutoff is 3/11. The retained mass costs at most p/4≤1/8 by Mantel. Scaling to F gives cost at most (x/2)²/8≤1/50.

With at most three directions and exactly one genuine direction, the target also holds at every size. Label the genuine coordinate first, and orient the other one or two sets by their realized signs. Each X signature class is independent by the genuine coordinate. Make a host with a vertex for each X signature and each Y class. Join opposite first-sign X signatures when they share no positive one-sided coordinate. Join the two opposite genuine Y classes. Across the cut use membership. This host is triangle-free: X is bipartite, Y has at most one edge, and intersecting X signatures or disjoint Y classes cannot complete a mixed triangle. For each first sign, the X signature with every one-sided bit zero has the same open neighborhood as the *opposite* genuine Y vertex. Identifying these two pairs of twins leaves at most 2³+4−2=10 host vertices. The [weighted ten-vertex host certificate](../erdos128_eleven_complete.zip) proves the target for every graph mapping to it. This reduction is independent of the relative signature masses.

## Two genuine directions and a third set

First suppose x∈[29/50,2/3]. Other directions may occur. Partition X by the first two genuine signs into four cells of mass 1/4. Only opposite cells can be adjacent. Complete each opposite rectangle, except that two vertices in the third set must never be joined. The masses in the third set are e,e in one opposite pair and d,d in the other. Thus the template edge mass within X is

    1/8−e²−d² ≤ 3/32.

The vertices outside the third set on one fixed side of the first sign form an independent relative quarter of X. Each has degree 1/4 in this template. Omit relative mass a=1−1/(2x)≤1/4 from that quarter. The remaining half costs at most x/8−5x²/32. This decreases on the stated interval and is already less than 1/50 at 29/50. At x≥2/3 the independent-complement result above applies. In particular two genuine directions and any third direction suffice for x≥29/50.

Now assume exactly two genuine directions and exactly one further, one-sided direction. The [smaller-side theorem](ORTHOGONAL_NEIGHBORHOODS.md) covers x≤1/2. For x∈[1/2,29/50], let U be the largest global mass of any of the four genuine Y classes. Taking the independent X half that avoids this Y class, then taking b/2 from the heavier sides of the Y directions with priority on that class, gives a half of cost at most x(b/2−U)₊/4. Thus it suffices to consider

    U ≤ u(x)=(1−x)/2−2/(25x).

Drop one of the two Y signs of the first genuine direction, of mass w≤U, and retain every other Y vertex. Now select x−1/2+w from the first X sign adjacent to the dropped class. This mass fits since w≤u(x)≤(1−x)/2. Within that sign, first use its intersection with the complement of the one-sided set. This has mass x/4. The selected X vertices are independent and have no neighbors among the retained first-direction Y vertices. Each meets at most U from the second direction. Only the excess above x/4 can meet the one-sided Y class. The retained Y edges cost at most U², all in the second direction. The resulting bound is

    β ≤ u(x)[x−1/2+2u(x)] + (1−x)[3x/4−1/2+u(x)]₊.             (2)

For an exact short interval check, divide [1/2,29/50] into 32 intervals [l,r] of width 1/400. Since u decreases there, replace each u by u(l), each positive occurrence of x by r, and the factor 1−x by 1−l. All product factors are nonnegative. The largest of these rational upper bounds is 167828231/8537760000 < 1/50. The [exact replay](check_three_positive.py) includes all 32 comparisons.

Together with the cases of zero and one genuine direction above, and the [three genuine pairs](THREE_PAIRWISE_INDEPENDENT.md), this proves the assertion for exactly three directions in all orientations.

## Two one-sided directions

Suppose precisely two neighborhoods occur and they are neither equal nor complementary. Write A for their intersection, B and C for their differences, and D for the rest of X. All four have global mass u=x/4. Every vertex of Y sees A and exactly one of B,C. The set Y is independent and D is anticomplete to Y.

For x≤1/2 use Y alone. For 1/2≤x≤2/3 take all Y and the required x−1/2 from D, uniformly. Mantel gives cost at most (x−1/2)²/4≤1/144. For x≥4/5 either crossing neighborhood has independent mass at least 2/5, so independent-set completion applies.

For 2/3≤x≤73/100 let ρ be the density between B and C. Take A and B together with mass b/2 uniformly from C. This costs ρub/2. Alternatively take all Y and D, with the remaining mass z=3x/4−1/2 taken uniformly from either B or C, choosing the class equiprobably. In a random transversal of D,B,C there are at most two edges. Thus the mean density from D to the chosen class is at most 1−ρ/2. The second half has expected cost at most

    u²/4 + z[b/2+u(1−ρ/2)].

If the first half costs more than T=1/50, substituting ρ>2T/(ub) in the second bound gives u²/4+zV(x), with V(x)=1/2−x/4−T/(1−x). This is increasing on the interval: V≥6/25, V′≥−3/5 and z≤1/20 give (zV)′≥(3/4)(6/25)−(1/20)(3/5)>0. At 73/100 the cost bound is 343687/17280000 < 1/50. Thus for two one-sided directions the only cut sizes still left by these arguments lie strictly between 73/100 and 4/5.

In particular, under the stated pair-intersection condition, for **all x≥2/3** and any number of directions, the only remaining case is two one-sided directions in this open interval.
