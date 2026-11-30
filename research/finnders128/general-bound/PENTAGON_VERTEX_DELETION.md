# Deleting up to a sixty-first of the vertices to reach a pentagon

Suppose G is triangle-free and there is a set of at most n/61 vertices whose removal leaves a graph admitting a homomorphism to the five-cycle. Then G has a set of floor(n/2) vertices spanning at most n²/50 edges. The unremoved graph may have arbitrary size classes and missing edges. In particular the conclusion holds for graphs in which all the obstructions to such a homomorphism meet a fixed set of n/61 vertices. The half coefficient is sharp on a balanced pentagon.

Write q=1/61. If an independent set has mass at least 2/5, apply [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406). Otherwise take a pentagon labelling of the core after deletion. In units of total vertex mass, write C_i for its five classes. Their nonconsecutive pairs have mass at most 2/5. As the four classes besides C_i form two such pairs, each class has mass at least p=1/5−q. Each has mass at most P=1/5+q by using one other nonconsecutive class of mass at least p.

## Choosing labels using five neighbour counts

For each exterior vertex let v_i be its neighbour mass in C_i, and put E=Σ_i v_i v_(i+1). Write M for the missing permitted edge mass in the core. For each exterior vertex and each consecutive pair, its two neighbour sets have no edges between them by triangle-freeness. They give v_i v_(i+1) distinct missing edge mass. Therefore the sum of E weighted over all exterior vertices is at most qM.

Each exterior vertex will either receive a cycle label j or be included in every trial without a label. Use the ten equal-probability trials in the [pentagon selection argument](DENSE_PENTAGON_REPAIR.md). Include every unlabelled vertex, take two full nonconsecutive labels and fill the rest from a label adjacent to just one of them. Let Z be the unlabelled mass. The mean on the completed labelled template is at most 1/50−7Z/50+3Z²/25. The proof of the trial bounds uses only the core class masses and their two-class independence inequalities. Set

    l=(1/10−q)/(1/5+q),   h=(1/2−2p)/p,
    A=l/5,   I=(1+h)/5,   S=(2+h²)/5,   K=(2+h)/5,   B=A−qI/p.

Every permitted edge saves at least A upon deletion, and the expected inclusion products for distinct incompatible labels and for equal labels are at most I and S respectively. Every labelled vertex has expected inclusion at most K.

For every v in the five-dimensional box [0,P]⁵ at least one of the following six choices applies. For label j set d_j=(p−v_(j−1))₊+(p−v_(j+1))₊. The sixth choice leaves the vertex unlabelled.

    S v_j + I(v_(j−2)+v_(j+2)) ≤ B d_j + (A/q)E,
    K(Σ_i v_i + q) ≤ 7/50−3q/25 + (A/q)E.

The first inequality is tested for each of the five possible j. This finite algebraic lemma has an exact certificate. Split each coordinate at p, so each positive-part expression is affine on each side. The difference of the two sides of each inequality is affine in any single variable with the others fixed. One inequality that holds at every corner of a box holds throughout the box by successive interpolation. Starting with the 32 boxes, the checker accepts a box whenever one common choice holds at all its corners, otherwise bisecting its longest side. It finishes after visiting 3,342 boxes; all comparisons use integers. [Exact box checker](check_pentagon_deletion.py)

## Summing the six-choice bounds

Assign each vertex any choice certified for its neighbour vector. Write D for missing edge mass between labelled exterior vertices and their two permitted core classes. Each such vertex contributes at least d_j per unit mass to D. Its incompatible edges to the core cost at most the left side of the label inequality. An unlabelled vertex has degree at most Σ v_i+q. In expectation, edges touching these vertices cost at most K times their degree sum, since K≥1/2 and edges within the unlabelled set are counted twice there. Summing the local inequalities bounds these two costs together by

    B D + A M + (7/50−3q/25)Z.

The remaining incompatible edges join two labelled exterior vertices. Different incompatible labels have one common permitted core class, and identical labels have two. For each such class, the endpoints miss at least p combined neighbour mass there. Charging the edge cost according to this combined deficit and summing over the opposite endpoint charges at most (qI/p)D, since S/2≤I. The total is paid by A(D+M) in omitted template edges and by the saving 7Z/50−3Z²/25 since Z≤q. Some trial has cost at most 1/50. Pairwise rounding proves the ordinary floor-sized assertion.
