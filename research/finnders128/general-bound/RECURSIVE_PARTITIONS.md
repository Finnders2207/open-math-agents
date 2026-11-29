# Recursive equal partitions in triangle-free graphs

For any k ≥ 2, a unit-mass weighted triangle-free graph admits a fractional partition into k parts of mass 1/k with total internal edge cost at most C/(2k²), where

    C = 32 log(2) − 64/3 < 0.848.

For example, k=10 permits C=399/500. The exact recurrence below gives a separate bound for each k. If every weighted induced remainder has an independent set of at least one quarter of its mass (in particular, if the graph has fractional chromatic number at most four), C=1/2 suffices for every k. This last constant is sharp, as witnessed by a complete bipartite graph whose small shore has mass 1/(2k). Indeed if its mass in the parts is x_i, the cost ∑ x_i(1/k−x_i) is minimized by putting the small shore into one part.

## Choosing a part

Use units in which a part has mass one. First peel off independent parts of mass one, splitting a vertex into independent twins when necessary. Once no such part is available, all neighborhoods have mass at most one. This also holds after decreasing any of the remaining vertex weights. The mean degree q in a remainder of mass m thus belongs to [0,1]. The uniform fractional partition has total cost q/2 in these units.

For m=1, Mantel's inequality gives total cost at most 1/4. For m=2,3, Theorems 1.1 and 1.6 of Balogh, Clemen and Lidický also give total cost at most 1/4. Their theorems for sufficiently large divisible orders apply to rational vertex masses by replacing each vertex by equally weighted independent twins and then taking arbitrarily many copies of each twin. For real masses, approximate by rational masses with the same total and pass to a convergent subsequence of the fractions of each vertex in each part. The constraints and cost are continuous. For graphs satisfying the quarter-independence hypothesis we peel until at most three parts remain, proving the sharp assertion above. [Balogh, Clemen and Lidický](https://arxiv.org/pdf/2203.15764)

Now take m ≥ 4. For a random vertex y sampled by weight, let s be the mass of its neighborhood, and L the integral of degrees on its neighborhood (using the current vertex masses of total m). The expectation of L is the second moment of the degrees and the expectation of s is q. Consequently some vertex has L−qs/2 ≥ q²/2. Since L ≤ s, this choice has s ≥ q²/(2−q).

Put its entire neighborhood into the first part. Fill that part to mass one by taking the same fraction of every vertex outside the neighborhood. The leftover graph has weights scaled by (m−1)/(m−s) outside the neighborhood and zero inside. Write w=s/m and w₀=q²/[m(2−q)]. If the remaining m−1 parts were filled uniformly, the saving in twice the total cost over the original uniform partition would be

    2(1−1/m) w (L−qs/2)/(1−w)² ≥ G_m(q),
    G_m(q) = (1−1/m) w₀ q²/(1−w₀)².

This follows by expanding the same-part edge cost around the uniform profiles, using the independence of the neighborhood. [Single-part expansion](FRACTIONAL_FOUR_DENSITY.md)

The residual mean degree is q'=(m−1)(mq−2L)/(m−s)². Since L ≤ s ≤ 1 and (mq−2s)/(m−s)² decreases in s on this interval, q' ≥ max(0,(mq−2)/(m−1)). Its maximum degree is still at most one. Thus the remaining parts may be improved recursively. Define

    D₃(q) = max(0,q−1/2),
    D_m(q) = G_m(q) + D_{m−1}(max(0,(mq−2)/(m−1))).

Each D_m is nondecreasing on [0,1], by induction. Twice the total cost is at most q−D_m(q). The exact finite checker divides [0,1] into 256 intervals [l,u], bounds q−D_m(q) from above by u−D_m(l) and includes all possible smaller remainders. Scaling the masses back to one divides the cost by k². The construction gives fractional color weights; sampling part profiles subsequently can average the split twins back to the original vertices.

## A constant independent of k

For m ≥ 6 put A=m(2−q), t(x)=max(0,2−A/x) for x>0, and t(0)=0. The residual lower bounds at successive steps j are t(j), and t(3)=0. Where t(j)>0, the j-th saving G_j(t(j)) is at least (1−1/j)t(j)^4/A. The ratio t(x)/x is nondecreasing up to m, since A≥m. Thus the integral of t(x)^4 on [j−1,j] is at most t(j)^4 times the integral of (x/j)^3 on that interval. The latter integral is 1−3/(2j)+1/j²−1/(4j³) ≤ 1−1/j for j≥2. Summing and changing variables from x to t gives

    D_m(q) ≥ (1/A) ∫₀ᵐ t(x)^4 dx = ∫₀ᵠ t⁴/(2−t)² dt.

The derivative of q minus this last integral is nonnegative on [0,1]. At one, the integral equals 67/3−32 log(2). The finite checker bounds m=4,5 by 0.749, and the published m≤3 bounds are stronger. This proves the stated universal constant.

## Consequence for a sparse half

Assume every fractional half costs more than T=1/50. In an arbitrary cut write r=1/2+h for the larger side's mass, and d for its ordered internal density. Put c=1/(2r). The [fixed-marginal trial](BOUNDARY_REPLACEMENT.md) permutes floor(kc) full selections, one fraction {kc}, and zeros over an equitable partition of that side. With C_k from the recurrence or the [stronger convex potential](EQUITABLE_PARTITION_POTENTIAL.md), z=r²[c(1−c)−{kc}(1−{kc})/k], it saves at least z(d−C_k/k)/(2(k−1)) over uniform selection. If C_k/k < 8T, the half supported entirely on the larger side therefore yields

    T < d/8 − z(d−C_k/k)/(2(k−1)).

Solving for d and substituting back, the trial and its complement each save at least G = z(8T−C_k/k)/(2(k−1−4z)). The denominator is positive since z≤1/4 and k≥4. One can always use G=0. The code computes a lower bound on z on each imbalance interval, using z=h/2−r²{kc}(1−{kc})/k and the distance of k(1−c) to its nearest integer. The resulting lower bound on G is valid because the expression increases in z.

For any specified side S of mass 1/2+x, write j_S for its edge mass in global units. At upper density u≥ρ, each side satisfies

    2j_S ≥ 2T + u x + 8T x² − (u−8T)|x| + 8r²G.             (1)

For the larger side this is the supported-half inequality j_S > 4r²(T+G). For the smaller side, mix the supported half with its complement with probabilities 1−c and c. Their expected cost before the saving is c²j_S+c(1−c)ρ/2. Rearranging gives j_S > 4r²(T+G)−(2r−1)u/2. These are the two branches of (1). Adding (1) over the two sides yields the total cut inequality used in earlier certificates. The one-sided version can be used for any set defined by adjacency patterns to fixed sampled roots.

The function cut_line(u,anchor) lower-bounds 4T+16Th²−2(u−8T)h+16r²G by intercept+slope·h² on [0,1/2]. It checks each interval individually using exact fractions. The one-sided lower bound is then (intercept+slope·x²)/2+u x. Products of two independent fresh vertex indicators evaluate x² in conditional expectation. Setting j_S=0 for an independent side of prescribed mass rules out that mass when the margin in independence_margin is nonnegative. [Exact recurrence and inequalities](recursive_partition_rows.py)

## A stronger upper bound on independence under failure

At ordered density at most 0.192, a counterexample would have independence ratio strictly less than 0.255. The corresponding bounds at 0.193 and 0.195 are 0.259 and 0.266. To prove them, trim a hypothetical independent set A to the stated ratio a. Write r=1−a, c=1/(2r), E=ρ/2, C for the crossing edge mass from A, and G for the supported-half saving on its complement. The uniform complementary half containing A costs c(1−c)C+(1−c)²E. Failure after taking the saving implies

    C > (T+G)/[c(1−c)] − (1−c)E/c.

There is a vertex in A with at least C/a neighbors by mass. Those neighbors form a second independent set B outside A. Trim it to any mass b at most this lower bound and at most 1/2−a. The complement of A∪B has mass t=1−a−b ≥ 1/2. Write J for the edge mass from A to B. Applying the smaller-side inequality above gives

    J > 4t²(T+G₁) − (2t−1)E,

with G₁ the supported-half saving at c₁=1/(2t). On the other hand, take A, avoid B, and fill a fraction p=(1/2−a)/t of the complement. Mix this with its complement using probabilities 1−p and p. The original mean cost is p(1−p)(E−J). The local ordered density in the complement is greater than 8T, so its equitable partitions give a saving G₂ at marginal p. Thus J < E−(T+G₂)/[p(1−p)]. Replacing E by its upper bound in both estimates proves impossibility if the lower bound meets the upper. The function two_set_margin selects b by rounding down to the nearest 1/10000 and checks this contradiction exactly. For u=0.192 and a=0.255 the stronger partition estimate uses b=0.1820, gives J>0.013459 and J<0.013124, and hence rules out A. Triangle-freeness then bounds every degree by the same cap.

## Seven- and eight-position certificates

The conditional inequality (1) also works when a pattern p contributes a rational fraction f(p) to S. Split its vertices into independent twins of that fraction and its complement. An edge contributes its endpoint product to the internal cost. Both the size and the edge moments in (1) then agree with the moments of these fractions in the original graph.

The seven-position certificate recursive-959_5000.json uses 107 weighted inequalities on the interval [3831/20000,959/5000]. The eight-position certificate eight-24_125.json instead starts at the same lower endpoint and reaches 24/125. It uses 408 inequalities. On this latter interval the two-set argument excludes a neighborhood of mass 51/200. A second eight-position certificate, eight-77_400.json, uses 408 inequalities on [24/125,77/400], with a degree cap of 2549/10000 forced by the two-set argument. Combined with the [earlier unrestricted theorem](UNRESTRICTED_DENSITY_EXTENSION.md), these cover every ordered density through **77/400=0.1925**.

As in the [original flag certificate](ROOTED_DENSITY_CERTIFICATE.md), choose independent uniform vertices with replacement and condition on the labeled root type. A pair rule takes the product of the scores of two independent pairs of fresh vertices. After conditioning on the actual roots, its expectation is the square of the conditional mean. A cap_pair rule additionally multiplies by the cap less the adjacency indicator from a specified root to a fifth independent fresh vertex. The resulting conditional mean is the same square times the nonnegative difference between the cap and the root's degree. The cap_psd rule is identical with single vertices in place of pairs. The one-sided profile rules subtract the right side of (1), using the certified lower line and the product of fresh centered profile values to represent x². Two-sided cut, density and earlier square rules retain their earlier meanings.

Run `python3 check_capped_flags.py recursive-959_5000.json eight-24_125.json eight-77_400.json` with assertions enabled. The verifier computes every conditional coefficient with exact fractions and then averages over permutations. To enumerate eight-vertex types, it starts with one representative of each seven-vertex type and attaches an eighth vertex along every independent subset. Every eight-vertex triangle-free graph has such a deletion. Expanding each representative's orbit under all permutations enumerates the 4,682,270 distinct labeled graphs in 410 isomorphism classes. A negative average in each class contradicts the weighted sum of inequalities with nonnegative expectation.
