# Sparse halves for every cut into unions of balanced bicliques

Let G be triangle-free on n vertices. Suppose its vertices partition into two parts, each of which induces a disjoint union of complete bipartite graphs with equal color-class sizes in each component. Then some set of half the vertices spans at most **199 n²/10000 = 0.0199 n²** edges. The part sizes, component counts and crossing density are arbitrary. This closes the unequal-side gap in the [two-sided component theorem](TWO_SIDED_BICLIQUES.md). A component hypothesis is essential to the scope of this proof.

Write x≤b=1−x for the part masses, X for the smaller part, m=xb, and β for the minimum fractional half cost in units of n². Use relative component masses w_i on X and v_j on Y, sorted in decreasing order. Zero components may pad the lists. The proof also applies to finite weighted graphs when each component's two colors have equal mass. For ordinary graphs, moving selected mass between two fractional vertices gives a concave edge cost, so repeated endpoint rounding gives the ordinary half. Empty parts are immediate by taking one color from every component.

For a component pair put u_ij for its crossing density and P_ij for its even-minus-odd crossing density, normalized within the pair. With A=67/250 and C=29/125 the [pair inequality](BICLIQUE_CUTS.md) gives u_ij≤A+2C|P_ij| and u_ij≤1/2. Choosing one color of every component creates a half. Averaging any sign choices with their simultaneous reversal gives cost m/4 times the pair-mass-weighted mean of u_ij+σ_i ε_j P_ij. All sign response rules below insert sgn(P_ij) on each relevant input before taking the negative response. An arbitrary choice at zero suffices.

## Two halves involving the largest Y component

Put v=v₁, s=v₁+v₂+v₃, D=Σ_{j>1}v_j², q=Σ_i w_i². Let U=Σ_i w_i u_i1 and K=Σ_i w_i(u_i1−|P_i1|). The pair inequality gives

    0≤K≤A,     (1−2C)U≤A−2CK.                                  (1)

Indeed u−|P|≤min(u,A−(1−2C)|P|)≤A, and u≤A+2C|P| gives the second inequality. The sign of the largest Y component can determine the color of every X component. Orient the remaining Y components independently. This gives

    β ≤ m[(1−v)/2+vK]/4.                                        (2)

For a different half take **all** the vertices of the remaining Y components and one randomly chosen color of the largest. Their total mass is b(1−v/2). Put h=1/2−b(1−v/2). If h≤0, discard surplus mass, paying at most b²D/4 in internal edges. If h>0 then h≤x/2. In each X component choose the color responding to the largest Y sign as in (2), and retain a fraction 2h/x of that color. This makes mass h in X and produces no internal X edges. Crossings to the largest component cost hb vK/2 in expectation. Every selected X vertex is adjacent to at most half of each other Y component, since that component is complete bipartite and balanced. Therefore

    β ≤ b²D/4 + max(h,0)b[(1−v)+vK]/2.                         (3)

When h≥0, the largest Y color has enough mass to fill the deficit 1/2−x above all of X. Use a uniform fraction of a random color in that component. The cost bound is

    β ≤ x²q/4 + x(1/2−x)U.                                      (4)

For every v the same formula with 1/2 in place of U follows by filling the deficit with a common fraction of one random color in each Y component. The point of combining (2)–(4) is that failure of the first two demands a large K. Equation (1) then bounds U from above, and (4) forces a lower bound on q.

We also use two earlier estimates. Majority response to the top three Y signs gives β≤m(1/2−Cs)/4. A half entirely in Y gives

    β ≤ b²[v²+D−v min(v,1−x/b)]/4.                              (5)

For (5), start with all of Y and omit vertices of one color from each component until a half remains. The amount to omit in units of half the Y mass is 1−x/b. Omitting from the largest component first saves at least the displayed amount in square-mass units. [Omission and majority proofs](FIVE_BICLIQUES.md)

## Letting the receiving component choose its response rule

Classify components by rank: first, second or third, and all later ranks. A response to the first sign has expected correlation one with that sign and zero elsewhere. A response to the majority of the top three has correlation 1/2 with each of the three and zero elsewhere. In the following table the entries are probabilities in thousandths, including the probability that a side is responding. First choose Y signs fairly with probability .464 or X signs fairly with probability .536. Conditional on this choice, divide the applicable row's two probabilities by their sum. Each receiving component may choose its own rule.

| Responding side and rank | First sign | Majority of three |
|---|---:|---:|
| X, first | 0 | 464 |
| X, second or third | 0 | 464 |
| X, later | 464 | 0 |
| Y, first | 0 | 536 |
| Y, second or third | 72 | 464 |
| Y, later | 392 | 144 |

If the total subtraction coefficient on a pair is g, its contribution to the bracket in the crossing cost is at most A+(C−g/2)_+, since 2|P_ij|≤1. For the three successive rank groups, the residual coefficients 1000(C−g/2)_+ are the rows (0,0,0), (0,0,196), and (0,232,232), with X indexing the rows. The [sign enumerator](check_biclique_responses.py) derives these entries by enumerating fair input signs.

Set a=w₁ and c=w₁+w₂+w₃. The expected cost is at most m[A+L/1000]/4, where

    L = 196(c−a)(1−s) + 232(1−c)(1−v).

We may transpose X,Y. We also use two previous choices and their transposes: L=(1−c)(232−36v) and L=(1−v)(232−196a−36c). All six quantities are nonincreasing in each of a,c,v,s. For the new expression, the coefficient of c is 196(1−s)−232(1−v)≤0. [Earlier choice probabilities](TWO_SIDED_BICLIQUES.md)

## Rational cover

Run `python3 check_all_biclique_cuts.py` beside `check_component_balance.py`, with assertions enabled. The target is T=199/10000. For x≤1/4 we have m≤3/16. If Σv_j²≤2/5 the one-side omission bound is m(2/5)/4. Otherwise v≥Σv_j²>2/5 and (2) gives at most m(1/2−2C/5)/4. Both are below T.

For x∈[1/4,1/2] the verifier bisects the (x,v,s) domain. To upper-bound D write t=s−v=y+z where y=v₂≥z=v₃. Then D≤y²+z(1−v−y). This is convex in z over [max(0,t−v),t/2]. Its endpoint values are y²+z(1−v−y) at y=min(t,v), z=max(0,t−v), and t(1−v)/2 at the other endpoint. We can also use D≤v(1−v). These formulas explain the endpoint bounds in the verifier.

On each closed box the code first tries the majority bound, (5), and (3) with K≤A. Under the contrary assumption β>T it uses (2) and, where helpful, (3) to lower-bound K and hence upper-bound U, with (4) used whenever feasible throughout the box. It rounds the resulting lower bound on q **down** to a multiple of 1/500. The [component-mass cover](check_component_balance.py) then lists lower pairs (a,c) which cover every X distribution with at least that squared sum. In brief, flooring the three leading masses times N to i,j,k gives q≤[(i+1)²+(j+1)²+(k+1)(N−i−j)]/N². For each i,j only the smallest admissible k is needed for a lower pair. Removing dominated pairs preserves coverage. Here N is 400 or 1000. Finally the checker tests the six decreasing orientation bounds at the lower mass endpoints. All numerical operations in a successful proof use fractions or integers. The closed cover terminates at **2,880 leaves**, with maximum depth 25.

## Consequences for edits and imbalance

If the original component color masses differ, let d be the sum of their absolute differences in global vertex-mass units. Replace each pair of class capacities by their average, find a half by the theorem, truncate to original capacities and refill. Only d/2 mass can be lost and the refill cost is at most d/4. This gives **β≤0.0199+d/4**. The same proof allows dummy vertices of zero original weight. [Mass transfer](COMPONENT_PARITIES.md)

The theorem also applies if the two sides consist of bipartite pieces such that each vertex's crossing neighborhood in each opposite piece is monochromatic. Complete the missing internal edges of each piece: the monochromatic condition prevents a triangle. If deleting f n² original edges produces such a graph, restoring them costs at most f. Thus **f+d/4≤1/10000** suffices for the conjectured n²/50. In particular, within a triangle-free graph partitioned into bipartite components, a directly countable upper bound for f is the sum over vertices and opposite pieces of the smaller number of neighbors in either color, divided by n². Delete those minority edges in both directions; the union of the deletions has at most the stated size.
