# Six roots suffice at the one-third boundary

Every maximal triangle-free counterexample to the sparse-half conjecture with minimum degree at least n/3 has an induced six-cycle of vertices of degree exactly n/3, and every vertex of the graph has exactly two neighbours on that cycle. For a general counterexample at this degree the assertion applies to its maximal triangle-free extension on the same vertices. This reduces the entire boundary problem to the nine classes of pairs on that cycle. [Earlier reduction to two configurations](ONE_THIRD_OCCURRENCES.md) · [The nine classes](ORDERED_HEXAGON_HALVES.md)

The remaining task from the earlier reduction is catalogue host 2. Use its 25 independent four-set types, numbered from 0 in lexicographic order of their increasing index lists. Two disjoint types can have an edge. A third type disjoint from both must be their four-element complement. Thus a missing edge between vertices of disjoint types forces a common neighbour of that complementary type by maximality.

## A mass bound and its converse on active pairs

Use masses relative to n. Type 20 has mass z>0 and root indices {3,4,6,7}. Its only possible neighbours have types 5,6,14,15, of combined mass S. The other mandatory types 0,9,21,22 have combined mass C. Write L for the total of the sixteen optional types. The four roots indexed by type 20 have total degree 4n/3. They are seen four times by type 20, twice by the four types of mass C, once by each optional type and zero times by the four types of mass S. Hence

    4z+2C+L=4/3,     z+C+L+S=1,     S=1/3+z−L/2.

A vertex of type 20 needs at least n/3 neighbours. Thus S≥1/3 and L≤2z.

The sixteen optional types form eight pairs in the table. Each pair A,B forms a triangle of disjoint types with the indicated mandatory type D. Two original roots of type D distinguish A from B. Every A vertex sees the first root and misses the second. Every B vertex sees the second and misses the first. Type 20 intersects all three types, so a vertex there sees no vertex of the three.

| D | A | B |
|---|---|---|
| 0 | 16 | 19 |
| 0 | 17 | 18 |
| 22 | 1 | 11 |
| 22 | 2 | 10 |
| 21 | 3 | 13 |
| 21 | 4 | 12 |
| 9 | 7 | 24 |
| 9 | 8 | 23 |

If A is present, take a vertex of A and the root of D it misses. Maximality supplies a common neighbour in B. The converse holds as well. For any resulting edge xy with x in A and y in B, form the path r,x,y using the D-root r adjacent to A. Its three vertices have degree sum at least n. A vertex seeing two path vertices must see the endpoints, by triangle-freeness. Only a vertex in A can do so, because the complement of the types of r and y is A. Every vertex of type 20 sees none. Thus the mass of A is at least z. Using the other root proves the same for B.

An active pair therefore uses at least 2z. Since L≤2z and z>0, at most one pair is active. For each of the eight supports consisting of the nine mandatory types and one pair, six of the original root indices meet every type in exactly two positions. The accompanying checker enumerates the six indices. It also covers the smaller mandatory-only support. The selected occurrence graph is triangle-free and 2-regular on six indices, hence a six-cycle. Coincident roots would have identical neighbourhoods on that cycle, which is impossible. This proves the reduction.

## Direct sparse halves when an optional pair occurs

In this case each of A,B has mass z, and S=1/3. Type 20 is therefore complete to all four of its possible neighbour types. There are no edges between types 5 and 15 or between 6 and 14, since they share a neighbour of type 20.

The path count above is an equality. For each edge xy across A,B, every vertex of A sees y, and every vertex of B sees x. Every A or B vertex has such an edge by the same missing-root argument. Thus A is complete to B. A D vertex can see vertices on at most one side. Outside A,B its permitted neighbourhood is exactly the exterior neighbourhood of either distinguished D-root, of mass 1/3−z. Indeed a disjoint pair outside a triangle of present types must be complete by maximality. The disjointness table lists only the two triangles through D, and the other optional pair is empty. Hence each D vertex must see all of one side. Both resulting D classes are nonempty because they contain the two distinguished roots.

Splitting D gives a triangle-free upper graph on twelve classes. The eight choices give isomorphic graphs. Its rows all have four ones. The sum of its twelve weighted degrees is four, so minimum degree 1/3 forces equality on every row. The normalized weight polytope has four vertices. An exact two-cell interpolation certificate constructs a half of cost at most n²/54 on this entire polytope. Pairwise rounding gives a set of floor(n/2) vertices. [Interpolation and rounding](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

Run `python3 check_six_root_boundary.py` beside the supplied datasets and earlier checkers. It checks the root incidences, all eight cases, the graph isomorphisms, the full weight polytope and the rational bound. The no-optional-type case still uses the six-root reduction.

For a graph requiring four colours, the remaining six-root case reduces further to two explicit sequences of templates. [Four-colour reduction and certificates](FOUR_COLOUR_BOUNDARY_WORDS.md)
