# A sparse half from 1039n²/5200 edges

Every triangle-free graph on n vertices with at least 1039n²/5200 edges contains floor(n/2) vertices spanning at most n²/50 edges. The edge threshold is (1/5−1/5200)n². The extremal half coefficient is sharp on a balanced blow-up of a pentagon. Norin and Yepremyan prove the existence of a positive density interval below 1/5. The argument here gives a numerical width using Andrásfai's Ramsey–Turán bound and Häggkvist's minimum-degree theorem. [Norin and Yepremyan](https://arxiv.org/abs/1311.5818) · [Ramsey–Turán theorem and proof, Theorem 1.1](https://arxiv.org/pdf/2001.11474) · [Häggkvist](https://doi.org/10.1016/S0304-0208(08)73552-7)

## Finding the five-cycle core

If the independence ratio is at least 2/5, apply Razborov's independent-set theorem. Otherwise write a<2/5 for that ratio. Take an arbitrarily large balanced blow-up of the graph with order N divisible by 65. This preserves edge density, independence ratio and minimum fractional half cost. A fractional half in a blow-up gives one in the original graph by averaging occupancies over each class. [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406)

Let q=1/65 and x=1−q. As long as the current minimum degree is at most three eighths of the current order, delete a vertex of minimum degree. Suppose qN vertices can be deleted. The deleted edges number at most (3/8)(q−q²/2)N²+3qN/16, by summing the current orders. The remainder has xN vertices and independence number at most aN. Choose a fixed rational b strictly between max(a,2x/5) and 2/5, taking N a multiple of its denominator too. Andrásfai's theorem bounds the remaining edge count, in units of N², by x²−4xb+5b². This quadratic strictly increases for b>2x/5. Its value at b=2/5 is 1/5−2q/5+q². Consequently the original normalized edge count is strictly below

    (3/8)(q−q²/2) + 1/5−2q/5+q² = 1/5−q/40+13q²/16 = 1039/5200

for all sufficiently large N. The fixed positive gap from choosing b absorbs the term 3q/(16N). This contradicts the edge hypothesis, including at its endpoint.

The process therefore stops with a graph of minimum degree greater than three eighths of its order after removing mass z<q. Häggkvist's theorem gives a homomorphism of this core to the pentagon. Write L_i for the five classes in cyclic order. Their nonconsecutive pairs are independent and have total mass at most 2/5. The four classes other than L_i split into two such pairs, so every class has mass at least p=1/5−q=12/65. Every core vertex misses at most t=2/5−3(1−q)/8=2/65 mass among its two permitted core classes.

## Fitting the removed vertices back into a half

Use the ten pentagon half selections from the [degree-threshold proof](DENSE_PENTAGON_REPAIR.md). For clarity, a removed vertex has a strong class if its neighbours there have mass greater than t. A neighbour in a class consecutive to a strong class would make a triangle, so there are at most two strong classes. With two strong classes assign the vertex their common neighbouring label. It then has no core neighbours at incompatible labels. With no strong class include the vertex in every half and leave it unlabelled. Write Z≤q for the unlabelled mass. Its vertices have degrees at most 5t+q.

With exactly one strong class i, the only other classes the vertex can see are i−2 and i+2, which are consecutive. Assign it a label that permits i and the heavier of its two weak neighbour sets. Write m for the lighter neighbour mass, breaking ties arbitrarily. Only this lighter set consists of incorrectly labelled core edges. The two weak neighbour sets are anticomplete to one another by triangle-freeness. Thus their product, at least m², counts missing permitted edges inside the core.

Each trial takes all unlabelled vertices, two full nonconsecutive labels, and the necessary fraction of a third label adjacent to exactly one of those two. Give the ten trials equal weights. As in the linked proof, their mean cost on the five labelled classes with all permitted edges present is at most 1/50−7Z/50+3Z²/25. The partial fraction is between l=(1/10−q)/(1/5+q)=11/28 and h=(1/2−2p)/p=17/24. Every permitted edge has inclusion product at least A=l/5 on average. For distinct incompatible labels, the product is at most I=(1+h)/5. For equal labels it is at most 2I.

Let D be the total missing edge mass between labelled removed vertices and their permitted core classes, and let M be the missing permitted edge mass inside the core. All these omissions save at least A(D+M). As in the linked proof, incorrectly labelled edges with both endpoints removed and labelled cost at most q I D/p. Indeed each such edge forces the two endpoints to miss at least p combined mass in every common permitted core class. There is one common class for different labels and two for equal labels.

For each removed vertex with just one strong class, its permitted weak class has neighbour mass at most t, so it contributes at least p−t to the missing-degree sum defining D. Its wrongly labelled core edges cost at most I m. Integrating m² over these vertices gives at most qM, since any missing core edge is counted by vertices of total mass at most q. Completing a square gives

    I m ≤ A m²/q + I²q/(4A),
    I²q/(4A) < (A−q I/p)(p−t).

After integration the first term costs at most AM and the second at most (A−q I/p)D. This pays for every wrongly labelled edge with labelled endpoints. Finally, each labelled vertex has average inclusion at most K=(2+h)/5. Since K≥1/2, edges meeting unlabelled vertices cost at most K Z(5t+q), counting their degree sum (and thereby counting internal edges twice). The inequality K(5t+q)<7/50−3q/25 pays this cost from the template saving. Some trial therefore has fractional cost at most 1/50. Pairwise rounding yields the ordinary floor-sized half. [Exact constants](check_dense_peeling.py)
