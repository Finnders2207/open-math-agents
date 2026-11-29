# Two fixed templates suffice for the next crossing rank

The rank-three theorem leaves a finite structural problem at real rank four. For a triangle-free graph in which each vertex sees half of the opposite part, it suffices at rank four to prove the weighted sparse-half inequality on **two fixed triangle-free hosts**, of orders 24 and 22. This is a reduction. The unrestricted weight inequalities on the two hosts are open in this work.

For a projective sign matrix A of size r by c, construct a graph on 2r+2c vertices. Give each row and column type two signed vertices. Within each part join each type's two signs. Across parts join (i,s) and (j,t) when st A_ij=1. An edge between opposite signs has no common neighbor, and any triangle would need such an edge, so the host is triangle-free. For a given graph, group its crossing rows and columns up to sign. Within a part an edge can only join opposite signatures. Filling all available edges and assigning each signed type its observed vertex mass therefore dominates every half cost. Zero masses are allowed. A host proof only needs weights under which every positive vertex sees half the opposite mass; one may also establish the stronger unrestricted weight inequality. Uniform fractional selection within each signed type followed by rounding gives ordinary vertex halves.

Here are the two projective sign matrices, up to transposition and reversing the representative signs.

* Take four independent coordinates as rows and the eight sign quadruples up to overall negation as columns. This gives the 24-vertex host.
* Start with the five rows (1,−1,−1,−1), (1,−1,−1,1), (1,−1,1,−1), (1,−1,1,1), (1,1,−1,−1). Take as columns all linear forms that are ±1 on those rows, choosing one representative per opposite pair. There are six, giving the 22-vertex host.

To verify completeness choose four independent columns of a rank-four crossing sign matrix. Its projective row types evaluate on them as a subset R of the eight sign quadruples up to negation. The values on these basis columns determine each entire row. A possible column is a linear form taking only sign values on R. Choose four independent rows in R. A column's values there, up to a common sign, have eight possibilities. Cramer's rule determines the linear form in each case. Keep it precisely when its values on all of R are signs. The attached integer checker exhausts the subsets R of the eight quadruples, without estimating numerical rank.

| Size of R | Number of possible projective columns | Number of subsets R |
|---|---|---|
| 4 | 8 | 58 |
| 5 | 4 | 8 |
| 5 | 6 | 48 |
| 6 | 4 | 12 |
| 6 | 5 | 16 |
| 7 | 4 | 8 |
| 8 | 4 | 1 |

If either part has four projective types, the other part is included in the full projective four-cube, giving the first template. With both counts above four, five-row sets which admit six columns all have the displayed second form, up to coordinate permutations, coordinate signs and row signs. The checker verifies that single orbit. A six-row case has at most five columns, so transposition gives a five-row case with six columns. Subsets of either saturated pattern embed by setting unused weights to zero. This explains the two hosts. [Exact checker](rank4_templates.py)
