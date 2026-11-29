# Tuning the independent-set completion threshold

For a triangle-free graph with maximum independent mass α between 1/3 and 1/2, put s=1/2−α and k=max(0,3/4−2α). There is a fractional half of cost at most

    αs/2 + (81/800)k².

The published completion formula used in RESULT.md has coefficient 1/2. The bound here follows by freeing the degree threshold in the same greedy proof. [Argudo, Section 2](https://raw.githubusercontent.com/pma1999/erdos-128-sparse-halves/main/outputs/cut-independent.tex) · [Razborov, Section 4.5](https://arxiv.org/abs/2104.09406)

Work on an even blow-up so normalized masses of sets are multiples of 1/n and the half is integral. The fractional minimum and independence ratio are invariant under such a blow-up because a twin class has no internal edges and its contribution is determined by its total selected weight. For s=0 take the independent half. Fix a constant threshold t in [0,s]. From a maximum independent A greedily append vertices sending at most t normalized edges to the current set B, stopping at a half or when stuck. A completed half costs at most ts≤αs/2. Otherwise b=|B|/n<1/2, e(B)/n²≤t(b−α), and put h=1/2−b and d=1−α−b. Vertices outside B with more than b/2 neighbors (normalized) inside B form an independent set: two would share a neighbor. Hence we can take D of mass d outside B with every B-degree y in (t,b/2].

If some vertex of B sees at least mass h in D, add mass h from its neighborhood there, at cost at most H=t(b−α)+bh/2. Writing v=b−α gives H=αs/2+(t+1/4−α)v−v²/2. Its excess is at most max(0,t+1/4−α)²/2.

In the remaining case, take a uniform vertex of B, include its neighbors E in D, and select the remaining D vertices at common rate (h−r)/(d−r), where r is the mass of E. This profile has mass one half. Its cost is bounded by the sum of t(b−α), the edges from B to E, and

    (b/2)(h−r) + r(h−r) + (h−r)²/4.

These three terms bound B to the rest, E to the rest, and edges within the rest by Mantel's inequality. The displayed polynomial is concave in r. Write R=E[r]≤h. Each z in D belongs to E with probability y/b, where y is its B-degree. Applying y²≤(t+b/2)y−tb/2 and summing gives average B-to-E cost at most (t+b/2)R−td/2. Adding terms, and maximizing the resulting concave quadratic over R≤h, gives

    bh/2 + t(b−α)/2 + max(0,h−t)²/3.

Indeed the quadratic before maximizing is t(b−α−d/2)+bh/2+h²/4+(t+h/2)R−3R²/4. Its value at h is the displayed expression without the last term. Its unconstrained maximum is at (2t+h)/3.

The last bound is at most αs/2+(s−t)²/3. To check this, bh/2+t(b−α)/2 equals αs/2+(1/4−α+t/2)v−v²/2, and 1/4−α+t/2≤1/2−3α/2≤0. Finally take t=s−11k/20. Here 0≤k≤s, so the threshold is admissible. The two possible penalties are bounded by (81/800)k² and (121/1200)k² respectively. This proves the claim.
