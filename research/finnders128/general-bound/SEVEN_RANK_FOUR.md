# The sparse-half bound at group order 2,401 and exponent seven

Let S be an inverse-closed union of conjugacy classes in a group of exponent seven and order 2,401. If its simple Cayley graph is triangle-free, it has a floor-sized half spanning at most n²/50 edges. Here is the extension of the [order-343 and density-range proof](ORDER_SEVEN.md).

## A second independent linear character

We can use the earlier result except in the density interval [0.222,0.245] when a linear least character χ of order seven exists. Put h=n/7=343. For a positive phase i write B=S_i and D=S_(-2i). Let c=|B|/h and d=|D|/h in this paragraph. The two triples of phases used below are (2,2,3) and (3,3,1).

For an irreducible representation π the central group-algebra elements h⁻¹Σ_(s in B) s and h⁻¹Σ_(s in D) s act by scalars v and z. Use weights (dim π)²/7 on the irreducibles. The sums of |v|² and |z|² with these weights are c and d by the trace of the regular representation. The sum of v²z is zero: any three steps whose product is the identity give a triangle. The seven powers of χ contribute c², d² and c²d to the respective sums. Hence outside those seven representations,

    c²d ≤ (max |v|) sqrt(c(1−c)d(1−d)).

Some representation therefore has |v|≥L, where L²=c³d/[(1−c)(1−d)]. If v is nonzero its seven twists by χ are distinct, since twisting multiplies v by the seven different seventh roots of unity. That orbit contributes (dim π)² |v|²≤c(1−c)≤1/4. A nonlinear constituent of a finite seven-group has dimension at least seven. Whenever L>1/14, the maximizing representation is thus a linear character, independent of χ. Twisting it aligns its coefficient to have real part at least cos(π/7)L>9L/10. The latter numerical inequality also follows from cos²(π/7)=(1+cos(2π/7))/2 and the rational cosine brackets of the [scalar verifier](check_order_seven.py).

The scalar subdivision with kernel size 343 leaves 801 possible integer tuples. For each, the [plane checker](check_seven_rank_four.py) computes a lower bound for L by integer square root at scale one million, checks that it exceeds 1/14 for the chosen orbit, and uses the larger available real-part bound from the two triples. This gives a quotient onto the additive plane of order 49 with coordinates from χ and the new character.

## The support constraints in the plane

For each plane point p let x_p be the relative density of S in that cell and let y_p indicate occupancy. Both are symmetric under p↦−p. The common kernel has order 49, so y_p/49≤x_p≤y_p. The mean of the seven x_(i,j) at a fixed i recovers the original scalar density. The real part of the heavy coefficient is the same mean with weights cos(2πj/7). Minimality of χ compares its eigenvalue to every other linear character of this plane.

If the origin cell is occupied, its step generates seven-cycle lines within every cell, giving x_p≤3/7. For an occupied nonzero p the same seven-cycle argument on each affine line parallel to p gives Σ_(q in line) x_q≤3. Indeed averaging a uniform starting vertex in the first cell yields the seven relative densities, and its seven successive vertices meet the independent neighborhood S in at most three positions.

For p+q=r, occupancy of r forces x_p+x_q≤1. If all three are occupied, the normal product-set argument on the common kernel gives x_p+x_q+x_r≤1+1/7, because the index of the product stabilizer is a nontrivial power of seven. The following linear inequalities express these implications for binary indicators, allowing repeated indices:

    x_p+x_q+y_r ≤ 2,
    7(x_p+x_q+x_r+y_p+y_q+y_r) ≤ 29.

If an indicator is zero its density is zero, so the second inequality also holds in that case. These and the line inequalities are valid for noncommutative G because the quotient is abelian and every slice is conjugacy-invariant.

## Exact exclusion

The verification groups the finite scalar tuples by heavy phase and its size. A list of integer linear directions supplies bounds on the four means and the real heavy coefficient; the checker recomputes every bound directly from all tuples in the group. For a negative coefficient of the heavy Fourier term it uses an upper rational cosine bracket to obtain a lower left side. Thus each inequality used in the contradiction holds for the actual cell densities.

The [certificate](seven-rank-four.json) branches on binary occupancy. At a leaf the checker multiplies inequalities by positive integers and adds them. If the sum is a·z≤b then every coordinate is in [0,1], so a·z≥Σ min(0,a_j). A leaf passes only if this last integer strictly exceeds b. Run `python3 check_seven_rank_four.py` with assertions enabled; the scalar enumeration is regenerated before checking the four trees.
