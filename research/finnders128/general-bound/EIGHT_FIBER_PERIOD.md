# A second quotient for an order-eight least character

Let G be a triangle-free abelian Cayley graph on a finite group Γ of exponent dividing eight. Use the eight fibers and normalized connection-set sizes xᵢ from [the dyadic half theorem](DYADIC_HALVES.md). If either x₀>1/4 or x₂>1/4, G satisfies the sharp Erdős sparse-half bound. Thus the unresolved region for that theorem additionally has x₀,x₂≤1/4.

We only need the case 3/8 < 4(1+√2)/25 < x₃−x₁ and x₃≤1/2. Put K=ker χ, h=|K| and B=S∩F₃. The group splits as Z₈×K because every lift of a generator of Γ/K has order eight. Via this splitting, B can be regarded as a subset of K. If x₀>1/4, B−B avoids more than a quarter of K. If x₂>1/4, B+B avoids more than a quarter since the steps in F₆ are its forbidden set there.

Let H be the stabilizer of the relevant sum or difference set, M=[K:H], and let r be the number of H-cosets met by B. Kneser's addition theorem gives at least 2r−1 occupied cosets in B±B. Since r>3M/8, every M divisible by eight gives 2r−1>3M/4. If M=4 then r≥2 gives 2r−1≥3. Each contradicts having strictly more than one quarter missing. The case M=1 also contradicts a missing element, so M=2. Then r=1. The set B fills more than half of its one coset, so B+B and B−B both fill the zero coset in K/H. [DeVos's proof of Kneser's theorem](https://arxiv.org/abs/1303.3539)

In Γ/H=Z₈×Z₂, replace the second coordinate b by b+ci for a suitable c∈Z₂. This puts all steps in fibers ±3 in b=1. All steps in fibers 0 and ±2 already have b=1. If x₂>1/4, the steps at 2 have density greater than half of their one coset. Adding that slice to itself shows that the steps at 4 also have b=1. Take the half b=0. The only steps preserving it lie in fibers ±1, so its cost is at most 2x₁/32. Since x₁<1/2−3/8=1/8, this is below 1/50.

It remains to handle x₀>1/4. A step in F₀ translates S∩F₄ off itself, so x₄≤1/2. Use signs (−1)^(b+uᵢ) on the quotient; each sign has exactly half the vertices. With probability 1/2 take u identically zero. Otherwise let u be the indicator of four consecutive elements in the cyclic order 0,3,6,1,4,7,2,5. Translation by ±3 changes u on 1/4 of positions in that second trial, ±2 on 1/2, ±1 on 3/4 and 4 on all. A step with b=1 preserves the sign exactly when u changes. Thus the probability, over both the trial and a vertex, that a step preserves its sign is zero at 0, 1/8 at ±3, 1/4 at ±2, at most 5/8 at ±1 and 1/2 at 4. Within a fiber both b labels occur equally often, so one quarter of the same-sign directed edges gives the number of unordered edges in the positive half. Consequently

    32β ≤ (5/4)x₁+(1/2)x₂+(1/4)x₃+(1/2)x₄.

The signless Laplacian estimate for the original character gives

    2x₀+(2+√2)x₁+2x₂+(2−√2)x₃ ≤ 28/25.

Using x₀>1/4 and 2+√2>10/3 gives (5/4)x₁+(1/2)x₂ < (3/8)(28/25−1/2)=93/400. Adding the last two terms contributes at most 3/8. We get 32β < 243/400 < 16/25, as required. [Cai, Chen and Zhang](https://arxiv.org/abs/2610.14503)

The [integer checker](check_eight_period.py) verifies the stabilizer reduction on small kernels and the cutting probabilities on the quotient.

## Period four and a uniform bound below 0.020116

The period-four case can also be settled. Together the two reductions improve the upper bound for every triangle-free abelian Cayley graph of exponent dividing eight to

    β ≤ [84/25 + (5/2)(√2−1)] / [64(2+√2)] < 0.020116.

Here is the extra argument. Set w=x₃ and t=4(1+√2)/25. Assume w−x₁>t and w≤1/2. For either nonempty forbidden slice at 0 or 2, take the stabilizer H of B−B or B+B respectively. We treat both small stabilizer indices regardless of slice size.

For index two all steps in fibers 0, ±2 and ±3 have b=1. Write a and b' for the size fractions of the steps in fiber 4 with second coordinates zero and one. The half given by the second coordinate has 32β≤2x₁+a. If a≤16/25−2x₁ this suffices. In the other case, a>16/25−2x₁>39/100 since x₁<1/8. If x₁=0 the first cut always suffices since a≤1/2. Otherwise consider a step at 1. Its second coordinate must be zero: if it were one, its translate of the density-w steps at 3 would be disjoint from the density-a steps at 4 in a single coset of capacity 1/2, impossible since a+w>1/2. Now, for the same reason, every step at 1 has second coordinate zero and b'≤1/2−w. Choose u alone to be the four-term interval in the cyclic order with step 3, and take the sign (−1)^(b+uᵢ) deterministically. The fraction of each step preserving this sign is 0 at 0, 1/4 at ±1, 1/2 at ±2, 1/4 at ±3 and at 4 only the second-coordinate-one steps preserve it. Hence

    32β ≤ x₁/2+x₂+w/2+b' ≤ x₁/2+x₂+1/2−w/2.

For x₂≤1/4 this is <3/4−t/2<16/25. The case x₂>1/4 already follows from the first cut and a=0. This proves the assertion for index two at all slice sizes.

Now suppose [K:H]=4. The image of B meets at least two cosets, and at most two since three fill the quotient by sums or differences. The two occupied points differ by an element of order four: an order-two difference would give a nontrivial period in the quotient, since B±B is H-periodic. Thus K/H is cyclic of order four. Each of the two cosets contains more than h/8 points of B because w>3/8 and a whole coset has only h/4 points. Every sum and difference of two occupied cosets is consequently full. After choosing a generator and adding a multiple of i to the second coordinate, the two occupied positions of B at 3 are b=0,1. The only allowed position for S₀ is 2 and the only one for S₂ is 1. In particular x₀,x₂≤1/4.

Use the four-consecutive-values half from the character i+2b modulo eight. A step of residue j preserves its sign on fraction 1−min(j,8−j)/4 of vertices. Steps at 0 and ±2 never preserve it, and steps at ±3 preserve it on 1/4. At ±1 the proportion is at most 3/4. Write a,b',c,b' for the four masses in fiber 4 (the equality follows from inversion). Their total contribution to the sign-preserving step count in units h is c+b'. Always c≤1/4−x₂: when x₂>0 a translate of S₂ by one of its steps is disjoint from the class of mass c, and when x₂=0 this is just capacity. If x₂>1/8 then S₂+S₂ fills this class and c=0. Also x₀+a+c≤1/2: when x₀>0 a step from S₀ interchanges the two classes, giving a+c≤1/4, and when x₀=0 use their capacities.

If x₁>0, translate both occupied pieces at 3 by a single step at 1. The two translates land in adjacent classes at 4, hence one lands in an odd class of mass b'. Each translate has mass at least w−1/4. Disjointness gives b'≤1/2−w. The character half and the ordinary parity half therefore give, respectively,

    32β ≤ (3/2)x₁ + w/2 + c+b' ≤ 3/4 + w − 3t/2 − x₂,
    32β ≤ x₀+2x₂+x₄ ≤ 3/2 − 2w + 2x₂.

If the first right-hand side exceeds 16/25, the second is less than 43/25−3t <16/25. For x₁=0 and x₂≤1/8 the original consecutive-fiber half has 64β≤2x₀+2x₂+w≤5/4. For x₁=0 and x₂>1/8 use c=0 in the character half to get 32β≤w/2+b'≤1/2. This proves the sharp bound throughout the index-four case.

For the uniform estimate we may now assume that for each nonempty forbidden slice at j=0,2 the relevant stabilizer has index M≥8. If B meets r of its cosets, Kneser gives xⱼ≤1−(2r−1)/M. Since w≤r/M and r>3M/8 with 8 dividing M, this implies

    w+xⱼ ≤ 1−(r−1)/M ≤ 5/8.

For an empty slice the same inequality follows from w≤1/2. Hence z=x₀+x₂ satisfies z+2w≤5/4. The signless Laplacian estimate is 2z+(2+√2)x₁+(2−√2)w≤28/25. Multiply it by 3/(2+√2) and add the inequality on z+2w with multiplier 2(√2−1)/(2+√2). The left side becomes exactly 2z+3x₁+w, the cost of the original consecutive-fiber half in units of h². Division by 64 proves the uniform bound. The same calculation gives the sharp 1/50 whenever z+2w≤[(32/25)(2+√2)−84/25]/[2(√2−1)]. Thus a remaining counterexample in this family requires both stabilizer indices to be at least eight when defined and z+2w to exceed that threshold.
