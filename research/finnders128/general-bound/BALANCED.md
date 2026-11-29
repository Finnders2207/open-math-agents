# The sharp sparse-half bound for balanced cuts of crossing degree n/4

Suppose a triangle-free graph on n vertices has a partition X,Y of equal size, and every vertex has exactly n/4 neighbors in the opposite part. Then it has a set of n/2 vertices spanning at most **n²/50** edges. The internal degrees in either part may vary. This proof is elementary and uses no maximum-cut theorem.

Assume n>0 and both parts nonempty. Normalize each part separately to have mass one and write expectations for independent uniform vertices of the indicated parts. Let S(x,y) be +1 on a crossing edge, −1 otherwise. All rows and columns have mean zero. Two vertices joined by an internal edge have complementary crossing neighborhoods: they cannot share a neighbor and their two neighborhoods have combined size equal to the opposite part. Equivalently their sign vectors are negatives.

## A family of halves

Fix x∈X and y∈Y. Take one sign class of the column S(·,y) on X and one sign class of the row S(x,·) on Y. Both classes are independent, each of size n/4. Write

    K(x,y)=E_{t∈X,z∈Y}[S(t,y) S(t,z) S(x,z)].

Taking the better relative signs gives a half of cost (1−|K(x,y)|)n²/32. Indeed, expand the three factors (1±S(t,y)), (1±S(x,z)), (1+S(t,z)). Every linear and quadratic term averages to zero by row and column balance or independence of the uniform indices t,z. The factor 1/32 includes |X||Y|/n²=1/4 and the three factors of 1/2. Thus it suffices that |K|≥9/25 somewhere.

Define ρ(y,z)=E_t[S(t,y)S(t,z)]. Averaging S(x,y)K(x,y) over x gives E_z[ρ(y,z)²]. Consequently max|K| is at least each such row average and at least their overall average.

## Three large column classes

Let p_X and p_Y be the ordered internal edge densities relative to their respective parts, so e(Y)/n²=p_Y/8 and likewise on X. If either is at most 4/25, the corresponding whole side is a sparse half. Assume both exceed 4/25.

Group the columns on Y into types up to a sign change, with masses v_1≥v_2≥⋯ summing to one. Within a type all correlations have square one. Hence max|K|≥v_1. Assume v_1<9/25, or the result follows already. All Y-edges lie between opposite signs of the same type. In a type of total mass v, the ordered edge density is at most v²/2. Therefore Σv_i²≥2p_Y>8/25.

These inequalities force v_2>3/10 and v_3>6/25. If v_2≤3/10, the vector (0.36,0.30,0.30,0.04) majorizes the type masses: the partial sums through indices one, two, three have the indicated upper bounds. Its sum of squares is 0.3112. If v_3≤6/25, use (0.36,0.36,0.24,0.04), whose sum of squares is 0.3184. Both contradict Σv_i²>0.32. The comparison follows equally by moving mass to the earliest coordinate under these caps, which only increases the sum of squares. All terminating decimals here are exact rationals.

## The other side forces extra correlation

Choose one representative of each of the three largest column types. For a uniform t∈X consider the three signs S(t,y_i). Group their eight signatures into four opposite pairs with masses w_r. An internal X-edge connects opposite signatures, hence p_X≤Σw_r²/2. Write ρ_ij for the three pairwise correlations of the representative columns. Expanding the indicator of a signature plus the indicator of its negative yields

    w_r=(1+r_1r_2 ρ_12+r_1r_3 ρ_13+r_2r_3 ρ_23)/4,
    Σw_r²=(1+ρ_12²+ρ_13²+ρ_23²)/4.

In the sum one representative r per opposite pair is used. The identity follows from the orthogonality of the four sign rows on these four pairs. Thus Σ_{i<j}ρ_ij²≥8p_X−1>7/25.

In the overall average of ρ², each same-type ordered pair contributes one. For distinct types among the largest three the squared correlation is exactly ρ_ij² regardless of which representative signs were chosen. Dropping all other nonnegative terms gives

    max|K| ≥ E_{y,z}[ρ(y,z)²]
            ≥ Σv_i² + 2 v_2 v_3 Σ_{i<j}ρ_ij²
            > 8/25 + 2(3/10)(6/25)(7/25)
            = 0.36032 > 9/25.

This finishes the proof. A witness can be found by comparing X, Y and the two relative signs for all pairs of opposite-part roots. The separate result in BIREGULAR.md treats unequal part sizes when the larger induced side is regular.
