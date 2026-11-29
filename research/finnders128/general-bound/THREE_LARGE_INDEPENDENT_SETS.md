# Three large independent sets and Petersen stability

There is an absolute ε>0 such that the following holds for a finite triangle-free graph on n vertices. If three independent sets each have size at least (2/5−ε)n and every pair intersects in at most (1/10+ε)n vertices, some floor(n/2) vertices span at most n²/50 edges. There are no assumptions on triple intersections or vertices outside the sets.

In fact, if the three masses tend to 2/5, their pairwise overlaps have upper limits at most 1/10, and the minimum fractional half cost has lower limit at least 1/50, the graph differs by o(n²) edits from a Petersen blow-up with all ten classes of size n/10+o(n). Each limiting overlap equals 1/10 and the limiting triple intersection vanishes. The uniform Petersen blow-up attains equality. The tolerance is existential.

Here and below |S| denotes mass relative to the full graph. Half profiles select fractions in [0,1] of total mass 1/2 and count unordered edges in units of n². The usual two-coordinate rounding and final deletion give the floor-sized conclusion.

## Three degree constraints

We first prove the rigidity assertion on an atomless probability space. We can work with measurable zero-one adjacency throughout. The passage from finite sequences and the justification for replacing a limit kernel by its support are given below. Statements about vertices or edges are up to null sets.

Suppose all three sets I_i have mass 2/5 and pairwise intersections at most 1/10. Write Q for the intersection of all three, P_i for the points lying in the two sets other than I_i and missing I_i, S_i for the points lying only in I_i, and D for those in none. Denote the masses by t,p_i,s_i, respectively for Q,P_i,S_i. Then

    p_i≤1/10,     s_i=2/5−t−p_j−p_k≥1/5,     h_i=1/5−p_i≥1/10.

The inequality on s_i follows by subtracting the two pair overlaps from 2/5 and adding t. In particular h_j+h_k=s_i+t for distinct i,j,k. Assume every half costs at least 1/50.

For distinct i,j, select I_i and any mass 1/10 from S_j. A selected vertex in S_j can meet only S_i and P_j in I_i. Thus its mean degree into S_i over any such selection must be at least h_j. In particular, if a positive mass in S_j has degree into S_i strictly below h_j, the mass having degree at most h_j must be strictly less than 1/10. Otherwise one could choose 1/10 with mean strictly below h_j.

In fact no positive mass can be strictly below this threshold in any direction. If there were such a deficit from S_j into S_i, let H⊂S_j be the vertices above h_j. Its complement in S_j has mass less than 1/10. Almost every vertex of S_k with a neighbor set of positive mass in H has degree into S_i strictly below s_i−h_j=h_k−t, because adjacent vertices have disjoint neighborhoods. All other vertices of S_k have degree into S_j less than 1/10, hence strictly below h_k. Thus S_k would be covered by two strict deficit sets, each of mass less than 1/10. This contradicts s_k≥1/5.

Every S_j vertex therefore has degree at least h_j into each of the other two singleton classes. It has neighbors in S_k, each of which has degree at least h_k into S_i. Disjointness on edges gives degree at most s_i−h_k=h_j−t into S_i. Consequently t=0 and all these directional degrees equal h_j exactly. Counting edges from both ends gives s_i h_i=s_j h_j. Since s_i=2/5−Σp+p_i, subtraction gives

    (p_i−p_j)(p_k−1/5)=0.

All p_i are at most 1/10, so they coincide at p. All singleton masses now equal s=2/5−2p and their directed degrees equal s/2.

## Recovering nine classes

The graph between the three singleton classes is a balanced blow-up of a six-cycle. Here are the details. For x∈S₁ the row N(x)∩S₃ has mass s/2. The S₃ row of almost every S₂ neighbor of x must be its complement by disjointness and equality of the row masses. Thus that complement occurs for at least half of S₂. There are at most two possible rows for almost every x, since three distinct such atoms of the row distribution would have total probability above one (rows are identified modulo null sets, for example in L¹). A single row is impossible since every point of S₃ has degree s/2 into S₁. Hence there are two, and each complementary row occurs on exactly half of S₂. By reversing S₁ and S₂ each row likewise occurs on half of S₁. The degrees from S₃ into S₁ force its two row sets to be complementary. Each allowed rectangle is complete by the degree constraint. Equivalently each S_i splits into two equal colors, with edges exactly between opposite colors in different classes.

Also S_j is complete to P_j. Its per-vertex degree to I_i for i≠j is at most s/2+p=1/5, and taking a uniform mass 1/10 from S_j in the earlier profile forces equality throughout. The three P classes are mutually independent and P_j misses all other singleton classes by membership.

Now |D|=3p−1/5≥0, so 1/15≤p≤1/10. Take the same color from the three S_i, forming an independent mass 3(1/5−p). Fill with 3p−1/10 from the P classes. Every added vertex meets at most 1/5−p in the selection. The bound

    (3p−1/10)(1/5−p)

is strictly increasing on [1/15,1/10] and equals 1/50 only at the right endpoint. Hence p=1/10 and D also has mass 1/10.

## The final tenth

Label the nine identified classes by the two-subsets of {1,2,3,4,5} other than 45. Give P_i the pair in {1,2,3} missing i. Give the two colors in S_i the labels i4 and i5. The nine classes each have mass 1/10 and their adjacency is disjointness of labels.

For v∈D let a_e(v)∈[0,1] be the fraction of class e adjacent to v. The positive support is independent in the nine-vertex graph, since its edge rectangles are complete. For every five-class set H spanning exactly two edges, let d_H be its largest internal degree. The half consisting of H costs exactly 1/50. Removing mass λ uniformly from a class of internal degree d_H saves λd_H/10. Adding the same mass in D introduces at most λ²/2 internal cost. Thus almost every v∈D satisfies

    Σ_{e∈H} a_e(v) ≥ d_H.

Indeed a positive mass violating this by a fixed amount could be used for a small λ to obtain a strict saving. Only finitely many constraints are involved.

Of the 512 support masks, exactly one is independent and meets each of the 30 constraints even when all positive entries are set to one. It is {12,13,23}. Each of these three labels belongs to a constraint whose support intersection has size exactly d_H, forcing its entry to equal one. The [integer enumeration](check_three_stars.py) constructs the five-class sets and verifies both statements. All D vertices now share a full neighbor class, so D is independent. It has precisely the adjacencies of class 45. This recovers the full uniform Petersen blow-up.

## Stability and the finite conclusion

For clarity, take any finite sequence in the stability assertion, with β the fractional minimum. Represent each graph by its zero-one step graphon. Pass to a cut-convergent subsequence respecting the eight membership classes. This finite-partition version of graphon compactness follows from the usual weak regularity and diagonal compactness proof, starting each refining partition with those eight classes and taking a subsequence of their masses. Null limiting classes may be discarded. The triangle counting lemma gives zero triangle density in the limiting kernel W. The fractional half cost is continuous in cut distance: for every selection f∈[0,1], the difference of the unordered costs is at most half the cut norm of the aligned kernels by layer-cake integration. Finite profiles and step-graphon profiles have the same minimum by averaging within vertex intervals. [Graph limit background](https://arxiv.org/abs/math/0408173)

The support indicator U of W is triangle-free almost everywhere and still has the marked independent sets, since W vanishes on each forbidden rectangle. Its minimum half cost is at least that of W. The rigidity proof above identifies U as the uniform Petersen blow-up. No positive edge mass can be missing in W on any allowed rectangle: every Petersen edge is contained in a five-class set spanning just two edges, by edge transitivity and the five-set minimum check. Taking that half would give W cost strictly below 1/50. Hence W itself is the zero-one template.

Cut convergence to a fixed finite zero-one template implies o(n²) edit distance to the corresponding blow-up. On each of its finitely many rectangles the signed discrepancy has one sign, so its absolute integral tends to zero. If a finite vertex interval is split between template classes under the alignment, independently give its vertex a label with the corresponding proportions. The expected edit count differs from the integral count by at most O(n) for diagonal pairs, and class sizes concentrate within o(n) when n tends to infinity. Bounded orders can instead be held constant or replaced by equal blow-ups. This proves the claimed edit stability.

For a counterexample sequence with ε→0 we can assume that its independence ratios are below 2/5, since larger ratios already guarantee a sparse half. The marked masses therefore tend to 2/5. The rigidity result gives Petersen approximations, which imply a sparse half by Norin and Yepremyan's Theorem 6.3. This contradiction proves the tolerance assertion. [Razborov, Corollary 3.7](https://arxiv.org/abs/2104.09406) · [Norin and Yepremyan, Theorem 6.3](https://arxiv.org/pdf/1311.5818)

## Nearly equal overlaps at other sizes

For every 0<η<1/5 there is ε>0 such that three independent sets of masses at least 2/5−ε suffice if their three pair overlaps differ from one another by at most ε and their largest overlap is at most 2/5−η. In particular the common approximate overlap need not be specified.

To prove this, take a putative counterexample sequence with limiting overlap w. Values w≤1/10 are covered above, and w≥1/5 by the [two-set theorem](TWO_LARGE_INDEPENDENT_SETS.md). For 1/10<w<1/5 work in a marked limit with all three set masses 2/5. The singleton and pair-only masses are s=2/5−2w+t and p=w−t. If t=0 then p>1/10 and selecting I_i plus 1/10 from P_i costs at most s/10<1/50.

If t>0, some ordered pair S_j,S_i has at least half of its source with degree at most s/2 into its target. Indeed if all six directions had more than half their source strictly above s/2, the high-degree sets in S_j and S_k into S_i would be anticomplete to each other. More than half of S_j would then have degree strictly below s/2 into S_k, a contradiction. On the available half of S_j the degree into I_i is at most p+s/2=1/5−t/2. For s≥1/5 this already supplies the required 1/10. For s<1/5 we may also use P_i, whose degree into I_i is at most s. These two fill classes are mutually independent and together supply at least s/2+p=1/5−t/2≥1/10. Thus in both cases we obtain a strict saving. This completes the proof.

A packing consequence follows without specifying any of the pair overlaps. For each such η there are a finite N and a positive δ such that N independent sets of masses at least 2/5−δ with every pair overlap at most 2/5−η force a sparse half. Partition the overlap interval into finitely many bins of width at most the preceding ε and color the edges of the complete graph on the N sets by their bins. The finite multicolor Ramsey theorem supplies a monochromatic triangle for sufficiently large N. Apply the three-set result with δ≤ε. This argument gives no practical bound on N.
