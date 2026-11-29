# The sharp sparse-half bound for three pairwise independent neighborhood tests

Let X,Y partition a finite triangle-free graph. Suppose there are three subsets A₁,A₂,A₃ of X such that every vertex of Y has as its X-neighborhood one of these sets or its complement, and all six occur. Assume each set contains exactly half of X and each two intersect in exactly one quarter of X. Then some floor(n/2) vertices span at most n²/50 edges. There is no condition on the sizes of the six Y classes, the relative sizes of X and Y, or the triple intersection in X. Uniform Petersen blow-ups attain equality and are the only equality cases.

Write x=|X|/n and b=1−x. On X record the signs of membership in the three sets. The four even triples r represent the four pairs of opposite triples. The signed mass differences in these four pairs are all equal, since multiplying them by the three coordinate rows gives zero and the common nullspace of those rows is spanned by the all-ones vector. Reverse all representatives if necessary, making the common difference h≥0. The four *total* pair masses are all 1/4: their expectations against each product of two coordinates vanish by the pairwise independence, and those three sign products together with the constant form four mutually orthogonal vectors on the representatives. Thus 0≤h≤1/4 and the heavy and light orientations of each pair have respective relative masses (1/4+h)/2 and (1/4−h)/2.

Every internal X edge joins opposite triples: vertices agreeing in any coordinate have a common neighbor in one of the six realized Y classes. An internal Y edge can only join complementary classes, since two half-sets of X are disjoint only when complementary. This permits independent selections of one orientation from each pair within either part.

The same result allows empty Y classes if each A_i and its complement are independent in X. This directly gives the only internal X-edge restriction used below.

## Choosing a half of Y

For each of the four heavy representatives σ consider selecting the three Y signs specified by σ. Each signed Y class occurs in exactly two such orientations. Their mean available mass is therefore half of Y. Choose one with at least half and select exactly a relative half within it. Denote by t_i the proportion of the selection in coordinate i, so Σt_i=1. Put a_r=Σ_i r_i σ_i t_i. These four numbers sum to zero. For r=σ we have a_r=1; the other three numbers are 2t_i−1 in some order. In particular Σ|a_r|≥2.

In each X pair choose the cheaper orientation o_r∈{1,−1}, where 1 means heavy, so o_r a_r=−|a_r|. Let k count the heavy orientations chosen. The selected X mass is x[1/2+h(k−2)]. Summing the selected Y-neighbor fraction (1+o_r a_r)/2 against the selected X class masses gives crossing cost, in units of n²,

    xb [1−Σ_r |a_r|/4 + 2h(k−2)]/8.

There are no internal edges in the selected classes. If some t_i≥1/2, resolve ties by orienting every X pair against coordinate i. This makes k=2 and the half costs at most xb/16. Otherwise the anchor correlation is 1 and the other three are negative. Then k=3 and we must remove global mass xh from the selected X classes. The three chosen heavy classes have absolute correlations summing to one. Remove the required mass from one of absolute correlation at most 1/3; it contains enough because (1/4+h)/2≥h. This saves at least xhb(1−1/3)/4 in crossing edges. In both cases we obtain

    β ≤ xb(1/16+h/12),

where β is the least normalized cost of a fractional half.

## All part sizes

For x≤2/5 use h≤1/4 to give β≤xb/12≤1/50. For x>2/5 the four heavy X classes form an independent set of mass x(1/2+2h). If that mass exceeds 2/5, take an independent half or use the [maximum independent-set completion bound](INDEPENDENT_COMPLETION.md) to obtain cost strictly below 1/50. Otherwise h≤1/(5x)−1/4 and substitution gives

    β ≤ (1−x)(x/24+1/60).

The expression equals 1/50 at x=2/5 and its derivative 1/40−x/12 is negative thereafter. Rounding a fractional half by shifting weight between two fractional vertices cannot increase the edge cost when the better endpoint is chosen. Dropping a possible last fractional vertex gives the required floor-sized set.

Equality forces x=2/5 and h=1/4, so X contains only the four equally sized heavy classes and is independent. The [one-sided half-degree equality theorem](ONE_SIDED_HALF.md) then forces a uniform Petersen blow-up. Conversely the Petersen graph in its disjoint-pairs model has four pairs containing a fixed symbol and six remaining pairs. On the four vertices the three complementary neighborhood partitions are the three ways to split four elements into two pairs. These obey the assumed intersections, and the uniform blow-ups attain equality.

With just the half-set assumption, let w₁≥w₂≥w₃≥w₄ be the four total X pair masses. The same favorable choice of σ gives the additional general bound xb[(1−w₃−w₄)/8+h/12]. Indeed the anchor has absolute correlation one and the remaining absolute correlations sum to at least one, so their weighted gain is at least w₃+w₄. The three-heavy repair uses only that each pair mass is at least h. A separate [orientation bound](THREE_UNEQUAL_PAIRS.md) applies even when the w_r are quite unequal.
