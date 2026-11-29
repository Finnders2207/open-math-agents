# A five-cycle classification from degrees into the other parts

Let a finite triangle-free graph have a partition into k≥3 nonempty parts, and suppose every vertex sees at least **two fifths of each other part**. Edges within parts are allowed. Then the graph is bipartite, or it maps to the five-cycle. In the latter case every part splits into five equally sized blocks labelled cyclically 0 through 4. Between distinct parts, vertices are adjacent exactly when their labels differ by ±1 modulo 5. Within parts only these same label pairs can be adjacent. The part sizes themselves may differ. The proof works for positive vertex weights with all proportions measured by weight.

If any relative degree into another part is strictly above 2/5, the graph is bipartite. At equality the second possibility occurs, for example by taking one vertex per label per part and all prescribed crossing edges. Taking a 5-cycle of labels and using the successive part indices 1,2,1,2,3 gives an odd cycle. This proves sharpness of the threshold for bipartiteness.

Write a_i for the mass fraction of part i, and E_in for the total number of within-part edges. There is a floor-sized half spanning at most

    (1 − Σ_i a_i²)n²/50 + E_in/10

edges, and in all cases the conjectured n²/50 follows. In the bipartite case a larger color class gives an independent half. In the five-label case every label has global mass 1/5. For any edge of the label cycle, take one endpoint label in full, half the other and all of the full label's unique nonneighbor that is also nonadjacent to the half label. For example take labels 0 and 2 in full and half of 3, charging just the pair 2,3. Choose the cheapest of the five label edges, at most e(G)/5, so this half costs at most e(G)/10. The exact number of crossing edges is (1−Σ_i a_i²)n²/5 and E_in≤Σ_i a_i² n²/5. Rounding along pairs of fractional coordinates until one reaches an endpoint cannot raise the minimum, by concavity of the edge count along that segment. For odd order discard the final fractional vertex. For three equal independent parts this gives n²/75.

First delete all within-part edges to form the crossing graph. The next two arguments classify this graph; the last section restores the original edges.

## Three parts

Normalize each of A,B,C separately to mass one. In A declare two vertices related when they have a common neighbor in B. This is equivalent to having one in C. In fact a shared B-neighbor has C-neighborhood of mass at least 2/5 disjoint from both of theirs. Their union in C therefore has mass at most 3/5 and their intersection at least 1/5. The argument is symmetric. Include each vertex as related to itself, and form the undirected graph of the relation on distinct vertices. Use the same definition in each of the other parts.

The relation graph on A cannot be complete. Let m be the mean relative degree from A into B, and d_b the proportion of A adjacent to b. We have 2/5≤d_b≤3/5, the upper bound following by picking a C-neighbor of b. For two independent uniform points of A, allowing repetition, the mean mass of the union of their B-neighborhoods is 2m−E_b d_b². Since d_b²≤d_b−6/25 it is at least m+6/25≥16/25. In a complete relation graph all these unions would be at most 3/5 because the vertices share a C-neighbor.

If the relation graph on A is disconnected, every b in B has all its A-neighbors in one component. Each component consequently has mass at least 2/5, so there are exactly two. Split B into two groups by the component its members see, and likewise split C. All four groups have mass between 2/5 and 3/5. A B-vertex and a C-vertex assigned to the same A-component have overlapping A-neighborhoods, so no edge joins them. Assign the two A-components opposite colors, and give each B- and C-group the color opposite to its assigned A-component. This is a bipartition.

Thus in a nonbipartite triple each of the three relation graphs is connected and noncomplete. Every vertex of a connected noncomplete graph belongs to an induced three-vertex path. From a vertex with a nonneighbor start a shortest path to a nonneighbor, and for a universal vertex use two nonadjacent neighbors.

Take such a path x,y,z in A. In B write S_x,S_y,S_z for their neighborhoods, of masses s_x,s_y,s_z. The endpoint neighborhoods are disjoint. Each consecutive pair has union of mass at most 3/5 because it shares a C-neighbor. Thus S_y intersects S_x in mass at least s_x+s_y−3/5≥s_y−1/5, and meets S_z in mass at least s_y−1/5 as well. These two disjoint intersections fit inside S_y. Hence s_y≤2/5 and equality holds throughout, including s_x=s_y=s_z=2/5 and both intersections having mass 1/5. This applies in C too. As every vertex lies on such a path in its part, every relative degree equals 2/5.

## The five blocks forced by one path

Keep x,y,z. In each of B and C, classify vertices by which of x,y,z they see. In order, the five types are

    0 = {x},   1 = {x,y},   2 = {y,z},   3 = {z},   4 = ∅.

Each has mass 1/5 by the preceding equalities. Two types sharing a root cannot be joined between B and C. Type 1 can therefore only see types 3 and 4, and type 2 can only see 0 and 4. The degree 2/5 forces all four indicated block pairs to be complete, in either direction. Type 4 now sees the entirety of types 1 and 2 and has filled its degree. Type 0 already sees type 2 and its only remaining available type is 3. Likewise type 3 sees types 1 and 0. Thus the exact allowed pairs are the edges of the cyclic label order

    0, 2, 4, 1, 3, 0.

Relabel these positions cyclically for the remainder of the proof. Given any a in A, let S be the set of labels it touches in B and T the set it touches in C. Both have at least two labels. T avoids the five-cycle neighborhood of S. If S contains two adjacent labels, their open neighborhoods cover four labels, leaving at most one for T. Any three labels include an adjacent pair. Hence S is a pair of nonadjacent labels, the neighborhood of a unique label i, and T must be the same pair. Vertex a has sufficient degree only by taking the entirety of these two blocks in both parts. Label a by i.

If m_i is the fraction of A with label i, a B-vertex of label j sees exactly m_(j−1)+m_(j+1)=2/5 in A. The constant solution is unique: subtract the equations at j and j+2 to get m_(j−1)=m_(j+3). All five masses are 1/5. This proves the description for a nonbipartite triple.

## Compatibility for any number of parts

If one triple is nonbipartite, fix the labelled pair B,C from its description. The argument with S and T labels every vertex in every other part using just its neighborhoods in B,C and the two degree lower bounds. In any new part the five sums m_(j−1)+m_(j+1) are at least 2/5, and their sum is exactly two, so all equal 2/5. Between any two parts outside B,C, vertices of identical or nonadjacent labels share a B-neighbor, excluding all those edges. Both remaining labels in the target part have total mass exactly 2/5. The minimum degree forces all remaining allowed edges.

Suppose instead every triple is bipartite. In a bipartition of a triple, each of its original parts must meet both colors. Otherwise the other two parts must lie entirely in the opposite color to obtain their neighbors in the first part, which rules out all edges between them. Each color within any original part has mass between 2/5 and 3/5. Between a pair of original parts there are precisely two connected components, one for each pairing of opposite colors. Indeed two vertices in the same color on one side have overlapping neighborhoods on the other, and all vertices have positive degree.

Fix parts A,B and orient the two blocks of A using those two components. For every other part C a bipartition of the triple A,B,C induces this same split on A, since the components of the A,B pair determine it. Orient C by its neighbors in A. For any pair C,D different from A, a bipartition of A,C,D must induce these same colors up to simultaneous reversal, because the A,C and A,D components determine both pairings. Hence all edges cross the resulting global bipartition.

## Restoring edges inside the parts

In the bipartite crossing graph, every part has both colors, each of relative mass between 2/5 and 3/5 as above. Two vertices of one color in the same part have neighborhoods of mass at least 2/5 in the same opposite-colored block of any other part. The block has mass at most 3/5, so the vertices have a common neighbor. Triangle-freeness prevents any restored edge between them. In the five-label case two vertices of identical or nonadjacent labels in the same part share an entire neighbor block in every other part, so restoration also preserves the five-cycle map.

The [finite audit](check_multipartite_fifths.py) enumerates the crossing graphs on three five-vertex parts. Every relative degree is either two or three, from the lower bound and triangle-freeness. Up to permutations in the first two parts there are 62 possible first pair graphs satisfying the degree constraints. For each, the checker exhausts multisets of five last-part neighborhoods, tests bipartiteness, and reconstructs the exact template in the other case. It tests 266 bipartite completions and one nonbipartite completion. These counts can include isomorphic completions under automorphisms of the first pair. The proof for general part sizes is independent of the audit.

The ordinary Andrásfai–Erdős–Sós threshold uses the minimum degree in the entire graph. Here the degree condition is imposed separately inside each other part. The proof above uses only neighborhood intersections and averages.

## Extension from two labelled parts

Suppose only that B,C are disjoint and each splits into five equal blocks with all crossing edges prescribed by the five-cycle as above. Allow arbitrary sizes for the rest of the graph and impose no partition on it. A sufficient condition for the whole triangle-free graph to map to the five-cycle is that **every outside vertex sees more than 3/10 of B and more than 1/5 of C**.

Indeed each outside vertex touches at least two labels on both sides, so the preceding argument gives it a label i with both supports equal to the two neighbors of i. On B it sees more than 1/10 of each of those two blocks in units of the entire B mass, since the other block has mass only 1/5. If two outside vertices have identical or nonadjacent labels, their supports share a B-block. Together their two neighbor sets occupy more than the weight of the block, forcing a common neighbor. Their adjacency is excluded. All original edges consequently respect the five-cycle, including those within B or C. The sharp sparse-half bound on a graph mapping to a five-cycle also allows unequal global label masses. [Bedenknecht, Mota, Reiher and Schacht, Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)
