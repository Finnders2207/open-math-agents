# A necessary condition at a worst weighting of a finite graph

Fix any finite simple graph H. Give its vertices strictly positive weights w_i of sum one. For 0≤z_i≤w_i with Σz_i=1/2, let Q(z)=Σ_{ij∈E}z_i z_j, D_z(i)=Σ_{j∈N(i)}z_j, and β(w)=min Q(z). Suppose w is a local maximum of β on the weight simplex. There exists a probability mixture of optimal halves z and thresholds τ such that

    E[(τ−D_z(i))_+] = E[τ]/2−2β(w)       for every vertex i.

Each τ satisfies D_z(i)≤τ whenever z_i=w_i and D_z(i)≥τ whenever z_i=0, with equality at a fractional coordinate if present. At most |V(H)| profiles are needed in the mixture. This condition uses no degree, cut, or triangle-freeness assumption.

## Proof including ties at exactly half a class sum

For a fixed order of the vertices, fill their capacities in that order until the half is full. The resulting profile is a continuous piecewise-affine function of w. A minimizing half can always be chosen of this form: varying two fractional coordinates along a transfer of mass makes the cost concave, so rounding them successively preserves the minimum. Consequently β is the minimum of finitely many continuous piecewise-quadratic costs.

At weights where no subset sums to one half, any minimizing ordered profile has a unique fractional vertex p. Put τ=D_z(p). The gradient of its cost, on the affine simplex, is represented by g_i=D_z(i)−τ on filled vertices and zero elsewhere. This follows by differentiating the filled masses w_i and the pivot mass 1/2 minus their sum. Transferring a little mass from a filled vertex to p, or from p to an empty vertex, gives the asserted threshold inequalities by first-order optimality. Thus g_i=−(τ−D_z(i))_+.

Consider all limits at w of such gradients of minimizing profiles along weights with no half-subset ties. This is a nonempty finite set: only finitely many filled sets and pivots occur, and their gradients extend continuously from each cell. The limiting profiles are optimal by continuity. If a previously fractional pivot becomes empty or filled, its marginal still equals τ and all threshold inequalities persist.

Project the limiting gradients to the tangent space Σv_i=0. Their convex hull contains zero. Otherwise strict separation gives a tangent direction v with positive dot product against all of them. Perturb v slightly inside those strict inequalities to avoid rays lying in any half-subset hyperplane through w. Along w+tv for all sufficiently small t>0 the filled sets for all orders are constant, and the costs are finitely many polynomials in t. One order minimizes on a whole initial open interval, since distinct polynomials change order only at isolated roots. The limit gradient of that order has positive dot product with v, so β(w+tv)>β(w) for sufficiently small positive t, contradicting the local maximum.

A convex combination of at most |V(H)| gradients therefore has constant coordinates (by Carathéodory in the tangent space). Taking the negative gives a common expected deficit at all vertices. For every individual profile,

    Σ_i w_i(τ−D_z(i))_+ = Σ_i z_i(τ−D_z(i)) = τ/2−2Q(z).

The first identity uses the threshold inequalities, and the second counts every selected edge twice. This identifies the common value and proves the claim. On a boundary face apply the proof to the positive support.

## Consequences for counterexample searches

Let m_i=E z_i. Then 0≤m≤w, Σm_i=1/2 and

    D_m(i) ≥ E[τ]/2+2β(w) ≥ 4β(w)    for each i.

The first inequality uses τ−D_z(i)≤(τ−D_z(i))_+, and the second uses nonnegativity of the common deficit. In particular the probability weights 2m give every vertex open-neighborhood mass at least 8β(w).

For the sparse-half problem, choose an inclusion-minimal support admitting a weighting with β>1/50, and maximize β on its closed simplex. All maximizers on that simplex have positive weights by minimality. Hence a counterexample on this support must pass the linear feasibility test Σm=1/2, 0≤m≤w, and D_m(i)>2/25 for every vertex. Dropping the capacity constraints shows that its support admits a fractional total dominating function of mass strictly below 25/4: scale 2m by 1/(8β). Here fractional total domination means that every **open** neighborhood receives mass at least one. This latter necessary condition drops the capacities w.

If H has maximum ordinary degree D, summing D_m(i) over the support shows that its size is at most D/(8β), strictly less than 25D/4 in a counterexample. All three 125-vertex Cayley hosts in our finite search have D=10, giving at most 62 vertices by this argument alone. The separate affine-plane bound of 60 is sharper for these hosts. The vertex-by-vertex feasibility test retains more information than that count.

For a check at the known sharp examples with uniform weights, [check_stationary.py](check_stationary.py) enumerates ten optimal ordered profiles on the five-cycle and sixty optimal five-sets in the Petersen graph (using the least outside marginal as threshold for an integral half). Their uniform mixtures have the common deficits 3/50 and 7/200 respectively.

There is a convenient way to cut out regions of weights by linear inequalities. For any vertex probability vector y, put a_j=D_y(j). If β(w)>1/50 at an interior maximizer then 2/25<Σ_i y_i D_m(i)=Σ_j a_j m_j. For **every** real t this last expression is at most t/2+Σ_j w_j(a_j−t)_+, by Σm=1/2 and 0≤m≤w. Consequently every such pair (y,t) supplies a necessary strict linear inequality in the original capacities. Its validity can be checked without an LP solver. An entire simplex of weights is excluded as a location of the maximum when its vertices all fail the same inequality.
