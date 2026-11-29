# How the degrees into a maximum independent set constrain a sparse half

In any finite triangle-free graph, let A be a maximum independent set of mass a strictly between 0 and 1/2, using uniform vertex mass 1/n. Write Y for its complement, y=1/2−a and h_i for the neighbor mass of vertex i in A. Let β_A denote the minimum normalized edge cost of a fractional half containing A. In the formulas below averages over i are uniform on Y. Put x_i=h_i/a and u=E x_i. There is a degree-sensitive bound

    β_A ≤ ay/2 − ay E[g(x_i)]/(1−u),

where g(x)=(1−x)(1/2−x)/2 for x≤1/2, and g(x)=(1−x)(1/2−x) for x≥1/2. This bound and the [unconditional completion bound](INDEPENDENT_COMPLETION.md) both apply. In particular, if u is below 3(4−√2)/16, approximately 0.48483, the following strict improvement holds:

    β_A ≤ ay/2 − ay [3(4−√2)/16 − u]/[2√2(1−u)].

There is also an absolute η>0 such that the conjectured n²/50 bound holds if a≥2/5−η and some maximum independent set A has

    E[(h_i/a−1/2)_+] ≤ η.

This last condition restricts only the excess above half. Individual vertices can have arbitrarily small degrees into A. No structure on the edges inside Y is assumed.

## Sampling nonneighbors of one root

Choose a root v in A with probability proportional to the mass of F_v=Y outside its neighborhood. Each such mass is at least 1−2a=2y: every degree is at most a by independence of neighborhoods. Take all A and a uniform fraction y/|F_v| of F_v, where bars denote mass. All these are fractional halves. Write δ_i=a/2−h_i, allowing either sign. Relative to the cost ay/2, the linear saving from i in F_v is proportional to δ_i. The two-vertex inclusion product for edges in F_v is at most one half the one-vertex fraction. On summing with the specified root weights, the saving is therefore at least

    y E[δ_i (a−h_i−d_Y(i)/2)] / E[a−h_i].

Indeed i belongs to a−h_i mass of roots' sets F_v. An edge ij in Y belongs to a−h_i−h_j=δ_i+δ_j mass of them, since the endpoints have disjoint A-neighborhoods. Summing this last identity over unordered edges produces the term E[δ_i d_Y(i)]. These statements use the uniform probability measure globally for degrees, and the common mass of Y cancels in the quotient. Also E[a−h_i]>0 since every F_v has positive mass. For δ_i≥0 use d_Y(i)≤a−h_i; for δ_i<0 use d_Y(i)≥0. The displayed estimate then gives precisely the asserted g bound.

For the linear version, both pieces of g lie above the same line (3(4−√2)/16−x)/(2√2): they are convex quadratics tangent to this line at x=1/2−(√2−1)/4 on the left and x=1/2+(2−√2)/8 on the right. Taking expectations yields the bound.

## Consequences at the two-fifths threshold

Write D=E[(1/2−x_i)_+] and H=E[(x_i−1/2)_+]. The same pointwise estimates give E g≥D/4−H/2. Thus failure of the sharp conjecture forces

    D < 2H + 4(1−u)(1/2−1/(50ay)).

If the η assertion failed, there would be counterexamples with independence ratios tending to 2/5 from below and H tending to zero. Ratios at least 2/5 already have sparse halves by completion. Since ay tends to 1/25, the display forces D to tend to zero as well. This contradicts the [one-sided stability theorem](ONE_SIDED_HALF.md), which applies when D+H tends to zero.

A numerical instance requires no stability input. For a maximum independent set of mass at least 39/100 whose outside vertices see on average at most 43/100 of it, the graph has a sparse half. For 39/100≤a≤2/5 the product ay decreases, so the worst endpoint is a=39/100. Substituting a=39/100 and u=43/100 in the linear bound gives an upper coefficient below 1/50. Monotonicity in u follows since (3(4−√2)/16−u)/(1−u) decreases in u. For larger a the unconditional completion result suffices.
