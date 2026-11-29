# Exact adjustment of complementary fractional halves

Let G be any finite graph with ordered edge density ρ=2e(G)/n² and normalized degrees d_i=deg(i)/n. Define Q(h)=Σ_{ij∈E}h_i h_j/n², counting each edge once. Write β for the least normalized cost of a fractional half and E_i for a uniform vertex average. Let h be any possibly random profile with values in [−1,1], m=E_i h_i, and R=ρ/8+E Q(h)/4. Then

    β [1 + 2 E|m| + E m²] ≤ R + [ρ E|m| − E(m E_i[(d_i−ρ)h_i])]/4.

In particular the right side is at most R+(ρ+E_i|d_i−ρ|)E|m|/4. The degree-error term vanishes on regular graphs. The bound allows a candidate profile to overfill one half and underfill its complement.

For each realization take the two profiles (1±(h−m)/(1+|m|))/2. Their total masses are exactly one half and each entry lies in [0,1]. Their average cost is ρ/8+Q(h−m)/[4(1+|m|)²]. Bound β by that average and expand Q(h−m)=Q(h)−m E_i[d_i h_i]+m²ρ/2. Multiplication by the positive denominator and averaging yields the inequality.

For an application to sparse halves, keep the hypotheses and notation of [PATH_FLOW.md](PATH_FLOW.md) but relax the per-side mean crossing-degree deviation limit from 0.001 to **0.0013**. The n²/50 conclusion still holds. Indeed if an independent set has size at least 2n/5 it follows from Razborov's Theorem 3.6 and Corollary 3.7. Otherwise each neighborhood being independent gives max d_i≤2/5. Hence E_i|d_i−ρ|=2E_i(d_i−ρ)_+≤2(2/5−ρ). [Razborov](https://arxiv.org/abs/2104.09406)

Use the PATH_FLOW profiles before correction, writing the two simultaneous flips as (1±h)/2. Then E|m|≤2λ(xη_s+bη_r), and R is the average cost already bounded by the crossing and internal estimates in that proof. If β>T=1/50 the centered inequality requires

    T < R + [(4/5−ρ)/4−2T] E|m|.

We dropped the nonpositive term −T E m². Bound ρ below by 2xb u+b²p, retaining only crossing and Y edges. The coefficient with this lower bound is positive on the stated parameter range. The [exact interval checker](check_centered.py) bounds the right side by 0.019933, contradicting the required strict inequality. This numerical contradiction establishes β≤1/50.
