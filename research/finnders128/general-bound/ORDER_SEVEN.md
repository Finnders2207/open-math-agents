# Sparse halves for groups of exponent seven

Let G be a finite group of exponent seven and let a conjugacy-invariant inverse-closed set define a simple triangle-free Cayley graph on n vertices. Write d for its degree divided by n. There is a set of floor(n/2) vertices spanning at most n²/50 edges in each of the following cases.

* The order of G is at most 343, with arbitrary density.
* The order is arbitrary and either d≤111/500 or d≥49/200.

In particular, any counterexample in this family has at least 2,401 vertices and degree fraction strictly between 0.222 and 0.245. There is also a result that uses only an equitable partition: if a triangle-free graph has seven equal parts with the cyclic degree pattern below, a first-harmonic quotient eigenvalue attains the least adjacency eigenvalue, and d≤217/1000, it has the same sparse half.

## Cuts from the seven parts

Put h=n/7. A vertex of part t has exactly h x_(i−t) neighbors in part i, with subscripts taken modulo seven. Write x=(a,b,c,e,e,c,b). Every normal Cayley graph with a linear least character of order seven has this partition into its character fibers. In the group of exponent seven, nonabelian least constituents have degree at least seven and are induced from linear characters, by the standard monomiality and degree theorems for finite p-groups. These are covered already by the [induced-representation bound](INDUCED_IRRATIONAL.md). The empty graph is immediate.

Set L_j=2 cos(2πj/7). The quotient eigenvalue at harmonic k, in units of h, is a+L_k b+L_(2k)c+L_(3k)e. The first is at most the second and third. Adding the degree gives the necessary inequality

    2a+(2+L_1)b+(2+L_2)c+(2+L_3)e ≤ 49/50.

This is the least signless Laplacian bound after multiplying by n/h=7. The three distinct cosine values are the roots of X³+X²−2X−1, by the seventh cyclotomic equation. [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503)

Choose either two or three full parts B. In units of h² their edge cost is |B|a/2 plus the sum of x_(i−j) over unordered pairs in B. Adding a fraction of part i outside B costs c_i=sum over j in B of x_(i−j) per unit of added mass for its edges to B. Fix a vertex in part t. Its neighborhood is independent, and supplies x_(i−t) units of mass in each available part i. Take this mass in order of increasing c_i until the total half has 7/2 units, whenever enough is available. The additional cost is exactly the sum paid to B.

There is a second construction for |B|=3. Use the cheapest remaining part i and put half a unit there. This part is regular internally with relative degree a and contains an independent set of relative mass w=max x_j, by an appropriate choice of the root part. If w≥1/2 the added internal cost is zero. Otherwise use this independent set and uniformly fill its complement to half a unit. Its internal cost is (a/8)[1−(w/(1−w))²], since all aw units incident to the independent set go to its complement. In either construction a half of cost at most 49/50 in units of h² suffices. Pairwise mass transfers round the fractional profile, dropping the last fraction for odd n.

## Restrictions on occupied parts

Whenever i+j=k and x_i,x_j,x_k are positive, each pair of these densities sums to at most one. For example fix an edge of difference k. Its endpoints have disjoint neighborhoods in the intermediate part, of densities x_i and x_j. Sign symmetry gives the other two inequalities.

In the exponent-seven case, any step generates cycles of length seven. Its cycles meet the independent neighborhood in at most three vertices each, giving sum x_i≤3. When a>0 one can choose this step in the kernel K of the character. Each cycle then lies in a single part, so every x_i≤3/7.

For a triple of occupied parts i+j=k, take the stabilizer P of the product of the first two step slices. These slices are conjugacy-invariant, so P is normal and contained in K. The product avoids the k-th step slice by triangle-freeness. Write m=[K:P]. Then m is a power of seven, and m=1 would fill the product fiber, contrary to its disjointness from an occupied slice. In the quotient by P the product is aperiodic. The normal product-set theorem implies that it occupies at least r_i+r_j−1 cosets when the factors occupy r_i and r_j. This gives

    ceil(m x_i)+ceil(m x_j)+ceil(m x_k) ≤ m+1.

If x_i+x_j+x_k>1, only powers m≤1/(x_i+x_j+x_k−1) can qualify. This is the only nonabelian product-set input. [Arad, Fisman and Muzychuk](https://doi.org/10.1006/jabr.1996.0191)

## Verification

Run `python3 check_order_seven.py` with assertions enabled. The [checker](check_order_seven.py) exhausts the fifteen nonempty patterns of occupied absolute residues. It branches on four closed rational intervals, bounding costs by upper prices and guaranteed lower supplies. A different root part can be used in each interval. The single-part cost decreases with the guaranteed independent mass. Every excluded interval is justified by one of the inequalities above. The order-343 computation restricts the four densities to multiples of 1/49 and the zero-part numerator to even values, since inversion has no nonidentity fixed points. This lattice also includes the possibilities at orders seven and 49, with the same parity. The two unrestricted density ranges use continuous interval covers.
