# Sparse halves for three unequal pairs of complementary neighborhoods

Let X,Y be a cut in a finite triangle-free graph. Suppose the neighborhoods in X of the vertices of Y come in at most three complementary pairs, with both members of every pair occurring. Suppose also that on X each crossing pattern occurs equally often as its opposite. Then a set of floor(n/2) vertices spans at most

    3|X||Y|/40 ≤ 3n²/160 < n²/50

edges. The six neighborhood classes on Y may have different sizes. There are no restrictions on the part sizes. Only the internal edges allowed by these hypotheses enter the proof.

The assumption on X follows if every Y vertex sees half of X and the induced graph on X has a fractional perfect matching. Indeed the independent X-neighborhood of a Y vertex captures half the incident matching weight. Every positive-weight matching edge must therefore meet that neighborhood exactly once. Consequently its endpoints have opposite crossing patterns across all Y vertices. Counting the incident weights in any pattern and its opposite gives the same total.

## Independent orientations

Use probability masses within each part and put x=|X|/n and b=1−x. Use three sign coordinates for the complementary pairs on Y. For fewer than three pairs one may duplicate a coordinate on X and give the added Y classes zero mass. Every vertex of X has a sign triple. Two vertices of X sharing a sign have a common neighbor in the corresponding realized Y class, so internal edges of X can only join opposite triples. This remains true with duplicated coordinates. Each signed Y class has an independent neighborhood of mass 1/2 in X. Y vertices from different, nonopposite classes have intersecting X-neighborhoods: disjoint half-sets must be complements. Thus choosing one sign per coordinate gives an independent set in Y.

Pair the X triples up to sign. Label the four pairs by the even-parity representatives r, and let w_r denote their total X masses. Each orientation has mass w_r/2. Take a relative half of Y supported on one side of each pair, allowing fractional selection. Write t_i for the proportion of the selection in coordinate i, so Σt_i=1, and write σ_i for its orientation. For pair r let a_r=Σ_i r_i σ_i t_i. Selecting the cheaper X orientation in each pair gives an independent half of X. A member of the chosen orientation sees a fraction (1−|a_r|)/2 of the selected Y vertices. Together the two halves span at most

    xb(1−G)/8,     G=Σ_r w_r |a_r|,

in units of n². It remains to show that some choice has G≥2/5.

## A three-coordinate inequality

For each r, the two Y orientations r and −r have total available masses adding to one. Choose one of mass at least one half. For any allocation of a half within it, the absolute correlation at r is 1. At the other three row pairs the correlations in absolute value are |1−2t_i|, one for each coordinate. This follows because two distinct even triples agree in exactly one coordinate. Also Σ_i |1−2t_i|≥1.

Order the four masses as w₁≥w₂≥w₃≥w₄ and write L for the sum of the smaller Y side masses in the three directions. For each of the first three row pairs r let i be the coordinate on which its representative agrees with representative 4. These three distinguished coordinates are distinct. Choose a feasible orientation from r,−r and maximize the fraction t_i it puts in coordinate i by using its available class there first. The other two nonanchor absolute correlations sum to at least 2t_i, since (1−2t_j)+(1−2t_k)=2t_i. The baseline contribution w₄ uses the sum of all three nonanchor absolute correlations. Hence

    G ≥ w_r + w₄ + 2 min_{j≠r,4}(w_j−w₄) t_i.

First suppose all gains are below some g<1/2. Anchoring at 1 gives w₁+w₄<g. Put z=w₄ and u_j=w_j−z for j=1,2,3. Then u₃≥1−2(w₁+w₄)>1−2g. Each distinguished t_i is at least twice the smaller side mass in that coordinate, since this mass is at most 1/2. Sum the three upper bounds for t_i from the displayed inequality, retaining the better denominator u₂ for the third anchor. With g′=g−2z and q=1−2g this gives

    4L < (2g′−u₁−u₂)/u₃ + (g′−u₃)/u₂
       = 1 − q/u₃ + (g′−u₃)/u₂.

Set D=1−g−2z=g′+q>0 and v=u₃. Since u₁<g′, we have u₂≥D−v>0 (use v<g′). If v≤D/2 the last upper bound is at most 1−q/v+(g′−v)/(D−v), an increasing function up to D/2 since its derivative is q(v⁻²−(D−v)⁻²). If v≥D/2 use u₂≥v to bound it by (g′−q)/v. Both estimates are bounded by 2(g′−q)/D: the numerator g′−q is positive since g′>u₁≥u₃>q. Consequently

    2L(1−g−2z) < 3g−1−2z.

Take g=2/5 and suppose again that every gain is smaller. The last inequality gives L<1/6, since (1/5−2z)/(3/5−2z)≤1/3. The larger Y signs have total mass B=1−L>5/6. The two largest can supply a half. Write M for the largest single mass; M≥1/2 would immediately give G=1, so M<1/2. Take all M, then fill from the second side. The two active coordinates split the row pairs into two aligned pairs of total weight W and two remaining pairs. The absolute correlations are one and 4M−1, respectively. Thus

    G = W+(1−W)(4M−1).

We have W≥w₃+w₄>1/5. Failure of G≥2/5 forces M<5/16. Now *every* two of the three larger sides can supply a half, since their combined mass is at least B−M>5/6−5/16>1/2.

For each pair take as much as possible from its larger side first. The same formula shows the two side masses are each bounded above by

    F(W) = [1+g−2W]/[4(1−W)].

Here W<g follows from the failure hypothesis. Let W₁≥W₂≥W₃ be the aligned row masses for the three pairs. Their sum is at least one: in every row at least two of the three signed coordinates agree, and hence that row counts in at least one pair. The two sides in the W₁ pair are bounded by F(W₁); the third belongs to the W₂ pair and is bounded by F(W₂). The function F is concave and decreasing on [0,g]. Since 2W₁+W₂≥1, Jensen's inequality gives

    B ≤ 2F(W₁)+F(W₂) ≤ 3F((2W₁+W₂)/3) ≤ 3F(1/3) = 33/40 < 5/6.

This contradiction proves G≥2/5. Rounding a fractional half by transferring mass between two fractional vertices gives a concave quadratic edge count, so an endpoint is no worse. Drop any remaining fractional vertex to obtain floor(n/2) vertices.

## Allowing different multiplicities on X

Retain three realized complementary pairs and suppose every Y vertex sees half of X. The four differences of the X masses at opposite triples, taken in the even representatives, have a common value: their linear combination against each of the three sign coordinates is zero, and these three equations have nullspace spanned by (1,1,1,1). Reverse all representatives if necessary so this value h is nonnegative. The heavy and light masses of pair r are (w_r+h)/2 and (w_r−h)/2, respectively, and h≤1/4.

Use the same Y half as in the three-coordinate inequality, which needed only the total pair masses w_r. Select the cheaper X orientations with their actual capacities. Let k be the number of heavy orientations selected. Since Σ_r a_r=0, expanding the crossing cost gives exactly xb[1−G+2h(k−2)]/8 and the selected X mass is x[1/2+h(k−2)]. Missing permitted internal edges only make any later repair cheaper.

When some t_i≥1/2 the sign of that coordinate gives a cheaper orientation at every pair, resolving ties, with k=2. Otherwise the four signed correlations have one of absolute value 1 and three of opposite sign whose absolute values sum to one. If k=3, discard global mass xh from the chosen heavy class with smallest absolute correlation among those three. It has sufficient mass and absolute correlation at most 1/3. This removes at least xhb(1−1/3)/4 crossing edges, so the penalty over xb(1−G)/8 is at most xhb/12.

If k=1, add global mass xh to one of the three unselected heavy classes. Choosing class j costs at most xh[b(1+|a_j|)/4+x(w_j−h)/2], including edges to its already selected light partner. Each heavy class can accommodate the fill. Average over the three choices, use Σ|a_j|=1 there and w_r≥h for the exceptional fourth pair. Combining with the initial saving xhb/4 gives in all cases

    β ≤ 3xb/40 + xh [b/12+x(1−4h)/6].

Here h is a difference of masses relative to X. The conjectured bound holds throughout x≤1/2 and h≤1/29, with no balance assumption on the six Y masses. Indeed their larger signs form an independent set. If its global mass is at least 2/5, the [independent-set completion theorem](INDEPENDENT_COMPLETION.md) gives a sparse half. Otherwise L>1−2/(5b)≥1/5.

Let G* be the maximum oriented gain for the pair weights w_r. The bound above on 2L(1−g−2z), applied as g decreases to G*, yields

    G* ≥ [1+2L+2z(1−2L)]/(3+2L) ≥ (7+6h)/17.

If G*≥1/2 the first inequality holds directly since z≤1/4 and L≤1/2. The fraction increases with L for z≤1/4 and is nondecreasing in z; use z=w₄≥h.

Apply the repair to a selection attaining G*. For 0<x≤1/2 the gain needed for β≤1/50 is at most

    1−8/(50xb) + 8h[b/12+x(1−4h)/6]/b ≤ 9/25 + 2h−16h²/3.

The difference (7+6h)/17−(9/25+2h−16h²/3) decreases on [0,1/29] and is positive at 1/29. This proves the assertion.

There is also room for additional neighborhood types when the projected X masses on the three leading pairs are antipodally symmetric. Assume every Y vertex sees half of X, and let τ be the fraction of Y outside those three realized pairs. Select relative halves of X and the leading part of Y by the symmetric theorem, then add a relative half of the remaining Y vertices from their heavier signs. The added set is independent, since internal Y edges can only join complementary columns, and has no edges to the selected leading classes. Its crossing cost is at most xbτ/4. Thus β≤xb(3+7τ)/40, which gives β≤1/50 for τ≤1/35, at any cut sizes.

If each additional pair has equal masses on its two sides, select the cheaper full side in each. The two complementary crossing columns have neighbor masses into the selected X half summing to x/2. The cheaper one therefore sees at most x/4, giving total added cost at most xbτ/8. The bound becomes xb(3+2τ)/40, sufficient for τ≤1/10. The leading three pairs can still have arbitrary side masses.
