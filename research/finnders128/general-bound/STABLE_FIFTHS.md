# Five-cycle homomorphisms below the two-fifths relative-degree threshold

Let G be triangle-free, with a partition into at least three nonempty parts. If every vertex is adjacent to at least **7999/20000 = 0.39995** of each other part, then G is bipartite or admits a homomorphism to the five-cycle. Edges inside the parts are allowed. In particular Erdős's n²/50 sparse-half bound holds, by the sparse-half theorem for graphs mapping to a five-cycle. The conclusion allows unequal part sizes and unequal label masses. [Bedenknecht, Mota, Reiher and Schacht, Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

Use separately normalized masses in each part, also permitting positive weights. Set ε=1/20000, p=2/5−ε, q=2/5+4ε. First keep only crossing edges. If all induced triples of parts are bipartite, the [two-component argument](MULTIPARTITE_FIFTHS.md) gives a global bipartition, valid here since each color in each part has mass between p and 1−p and 2p>1−p. The same inequality excludes any original edge within a color inside one part. Hence assume a nonbipartite crossing triple A,B,C.

## Neighborhoods in the triple

Use the relation in A of sharing a B-neighbor. It is equivalent to sharing a C-neighbor since any shared neighbor leaves room at most 1−p for the union of the other two neighborhoods and 2p>1−p. In each of the three parts this relation graph is connected and noncomplete. Disconnection splits it into exactly two components, as each component has mass at least p and 3p>1. Vertices in opposite parts assigned to the same component cannot be adjacent as 2p>1−p, giving a bipartition as before. Completeness would imply mean neighborhood union at most 1−p. With pair density m≥p the mean union is at least m+p(1−p) because each opposite degree d is in [p,1−p] and d²≤d−p(1−p). Here p>(1−p)².

Take an induced path x,y,z of this relation in A. In either opposite part write s_x,s_y,s_z for their relative degrees. The endpoint neighborhoods are disjoint, and each consecutive pair has union at most 1−p. Summing the two intersections inside the middle neighborhood gives s_x+s_y+s_z≤2(1−p). Consequently all three degrees are in [p,2−4p]=[p,q]. Every vertex of each part lies on such a path, so these degree bounds hold throughout the triple in both directions.

In B and C form five blocks numbered 0,1,2,3,4. Use x-only, x-and-y, y-and-z, z-only, and the remainder, respectively. The remainder includes any y-only vertices. Each intersection block has mass at least 3p−1 and at most q−(3p−1). Subtracting these bounds from the outer degrees, and using that block 4 has mass 1−s_x−s_z, puts all five block masses in

    [l,U] = [1/5−8ε, 1/5+7ε].

## Counting missing edges between the reference blocks

Call a cell intended if its row and column labels are consecutive in the cyclic order 0,2,4,1,3,0. Measure missing edge area by dividing missing pair counts by |B||C|. Let H bound the sum of missing areas in **all** intended cells. Put d=2U−p=15ε.

A vertex in block 1 can see only 3 and 4 across the pair because it sees roots x,y. A vertex in block 2 can see only 0 and 4. Each misses at most d of its two intended blocks. The same holds for columns 1,2. These eight cells together miss at most 4Ud. The total edges into column 4 from rows outside 1 and 2 have area at most U(q−2l)+2Ud. Indeed column 4 has total degree at most q per vertex and its two intended cells from rows 1,2 have total area at least (|B₁|+|B₂|)|C₄|−2Ud, with block sizes in their relative units.

Row 0 can see only columns 2,3,4 and row 3 only 0,1,4. Their two remaining intended cells, 0-to-3 and 3-to-0, therefore miss at most 2Ud plus the area of their edges into column 4. In total we can take

    H = 8Ud + U(q−2l) = 140Uε.

This bound concerns the full rectangles, allowing the exceptional vertices to be concentrated anywhere.

## Assigning labels from B and C

Use cyclic labels modulo 5 from here on. For any vertex outside B,C, call the labels in B where it has neighbor mass greater than τ=19/500 heavy, and likewise in C. It has at least two heavy labels on each side, since p>U+4τ. A heavy B-label and heavy C-label cannot be consecutive: the two neighbor sets have product greater than τ²>H and so contain an edge. As in the exact classification, the two heavy supports must both be the neighborhood of a unique label i on the five-cycle. Assign the outside vertex label i. In each of its two intended blocks on each side it has neighbor mass at least L=p−U−3τ.

In fact its total neighbor mass outside the two intended blocks, in either reference part, is at most F=H/L. For each unintended B-label j there is a consecutive C-label among the two intended ones. All pairs from the neighbors of our vertex in B_j to its neighbors in that C-block are missing. They contribute at least L times its neighbor mass in B_j to the missing area. The rectangles for different j have distinct rows, so their areas sum to at most H. Repeat with B and C exchanged. Each outside vertex therefore misses at most η=2U−p+F of the union of its intended blocks on each side and sees at least p−U−F in each intended block.

In particular every vertex of A has a label. Let m_i be the A-mass of label i and s_j=m_(j−1)+m_(j+1). Any original B-block j has at least p|B_j| edge mass to A by its minimum degree. The vertices in A with the two intended labels can supply at most s_j|B_j|. All others together send at most F to this block by the outside-mass bound. Thus

    s_j ≥ g = p−F/l,       m_i = 1−s_(i−2)−s_(i+2) ≤ 1−2g < p.

## Labelling the reference vertices themselves

For a vertex b in B, its neighbors in A touch at least two A-labels because no A-label has mass p. In C it has at least two original blocks with neighbor mass greater than η since p>U+4η. A touched A-label and one of these C-labels cannot be consecutive. Any A-neighbor of that touched label misses at most η of its intended C-blocks and would form a triangle with b. Hence the touched A-labels and the significant C-labels are both precisely the two neighbors of one label on the cycle. Assign b that label. The same argument assigns C vertices using A and the original B-blocks. A vertex relabelled in B or C sees only its two intended A-labels and sees at least p−U−3η of each of its two intended original blocks in the other reference part.

Consider any two vertices whose assigned labels coincide or are nonadjacent. Their intended label pairs intersect. If both vertices lie outside B,C, they each see more than U/2 in a shared original B-block, because p−U−F>U/2. For a vertex in B and one outside B,C use a shared original C-block, where the first sees at least p−U−3η>U/2 and the second also sees more than U/2. Use B instead if the reference vertex belongs to C. Finally, if both vertices are in B∪C, their two A-neighborhoods each have mass at least p. The union of their allowed A-labels omits a pair of nonadjacent cycle labels: for two distinct nonadjacent vertices these omitted labels are the two vertices themselves, and for identical vertices one can choose this pair inside the three omitted labels. Such a pair has A-mass at least g because it is the neighborhood of a cycle label. Thus both neighborhoods lie in A-mass at most 1−g<2p and intersect. In every case a common neighbor excludes the edge by triangle-freeness. This proves the homomorphism for all original edges.

The [rational checker](check_stable_fifths.py) verifies each scalar comparison and enumerates the label-support assertions on the five-cycle. The proof only needs the relative-degree lower bounds inside the chosen triple and the two lower bounds into B,C for vertices outside it once a nonbipartite triple is fixed.
