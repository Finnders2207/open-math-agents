# An explicit saving when outside vertices see less than half of a maximum independent set

Give each vertex of a finite triangle-free graph mass 1/n. Let A be a maximum independent set of mass 0<a<1/2, and let y=1/2−a. For v outside A put x(v)=|N(v)∩A|/|A|. All the following integrals use global vertex mass. Write

    D = ∫_(v outside A) (1/2−x(v))₊ dv,
    P(s) = ∫_(1/2<x(v)≤1/2+s) (x(v)−1/2) dv,     0<s≤1/2.

There is a fractional half containing all of A and costing at most ay/2 minus the following quantity, for every choice of s:

    (ay/2) max{0, sD/(1+3s) − P(s)}.                            (1)

In particular when D>0 there is a saving of at least

    (ayD/10) 2^(−ceil(10a/D)).                                  (2)

These estimates apply at every independence ratio below a half. The bound (1) uses the observed degrees and is often considerably larger than (2). Rounding gives a floor-sized set containing A at no greater cost. Edge costs count unordered edges in units of n². The same proof works for a finite weighted graph with independent mass and degrees at most a and an independent core of mass a.

## Two root constructions

Put H={x>1/2+s} outside A and T=V∖(A∪H). Split T into L={x<1/2−s} and M=T∖L. The set H is independent and has no edges to M, since adjacent vertices have disjoint neighborhoods in A. Thus |H|≤a and |T|≥1−2a=2y. Fix γ=s/(1+2s). For a root u in A write E=N(u)∩T and F=T∖E.

If any root has |F|<(1+γ)y, then |E∩L|>(1−γ)y. Indeed H together with E∩M is independent, so |H|+|E∩M|≤a, yielding |E∩L|≥1−2a−|F|. Take (1−γ)y mass from E∩L and another γy from the remaining outside capacity. The first selection is independent and costs at most a(1/2−s) per unit. The rest costs at most a per unit since every total degree is at most a. The saving below ay/2 is at least ay[(1−γ)s−γ/2]=ays/2. This is at least the right-hand side of (1), since D≤1.

Otherwise, for each root take A and a fraction t=y/|F| of F. All t≤c=1/(1+γ). Write h(v)=ax(v), δ(v)=a/2−h(v), and b(v)=deg_T(v) in global mass units. Average the costs with roots weighted proportionally to |F|. The saving from ay/2 is at least

    y / ∫_A |F| du  ·  ∫_T δ(v)[a−h(v)−c b(v)]dv.               (3)

In fact, before division the linear saving is y∫_A∫_F δ. The internal cost is y∫_A t e(F)≤yc∫_A e(F). An edge vw in T belongs to F at a−h(v)−h(w)=δ(v)+δ(w) mass of roots. This proves (3) even with signed δ.

The bracket in (3) is nonnegative because b≤a−h. Where x≤1/2 it is at least (1−c)a/2. Where x>1/2 it is at most a/2. Thus the integral is at least a²[(1−c)D−P(s)]/2. When this is positive, use ∫_A |F|≤a and 1−c=s/(1+3s) to obtain (1). When it is nonpositive, the zero saving follows from the [unconditional completion lemma](INDEPENDENT_COMPLETION.md).

## Removing the dependence on the degrees above half

Let N=ceil(10a/D) and take s_i=2^(−i) for i=1,…,N. A vertex of positive excess z=x−1/2 contributes to Σ_i P(s_i)/s_i by at most two times its mass: the included terms z·2^i form a geometric progression ending at most at one. Vertices above half form an independent set of mass at most a. Consequently the sum is at most 2a, and some index satisfies P(s_i)/s_i≤D/5. Since 1/(1+3s_i)≥2/5, inequality (1) gives a saving of at least ay s_i D/10. The least available s_i is 2^(−N), proving (2).

For a numerical application, suppose a=39/100, D≥1/5, and no vertex sees strictly between one half and nine tenths of A, including the upper endpoint (that is, P(2/5)=0). Formula (1) guarantees a saving of at least (ay/2)(2/55)=39/50000. The remaining bound is 0.02067. It gives a strict improvement on 0.02145. At a=79/200 under the same profile assumptions the bound is below 1/50: ay/2=1659/80000, and multiplication by 53/55 gives 87927/4400000<1/50.

This also gives a finite reduction of the [near-two-fifths theorem](INDEPENDENCE_NEAR_TWO_FIFTHS.md) to the [mean-deficit theorem](LOWER_HALF_NEIGHBORHOODS.md). In a hypothetical counterexample sequence with a tending to 2/5 from below, the excess of ay/2 over 1/50 tends to zero. Bound (2) then forces D to tend to zero. Dividing by the outside mass 1−a shows the mean relative deficit tends to zero, contrary to the mean-deficit theorem.

The [rational audit](check_completion_rigidity.py) reads the ten-vertex triangle-free graph6 enumeration used by the [endpoint checker](check_independence_endpoint.py). On 1,923 deterministically weighted examples it examined all 228 maximum cores with mass below half. It computes each exact optimum by enumerating profiles with at most one partially selected class. Formula (1) gave a strict improvement on 211 cores at one or more of the sixteen tested scales. In 306 individual tests the guarantee was positive even with P(s)>0.
