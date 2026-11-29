# Sparse halves at every crossing density for balanced biclique cuts

Suppose a triangle-free graph has a cut into two **equal-sized sides**, and each side induces a disjoint union of balanced complete bipartite graphs. Then some half of the vertices spans at most **n²/50 edges, at every crossing density**. The numbers and sizes of the components on the two sides may differ.

For arbitrary side sizes the same conclusion holds if the smaller side has at most three balanced biclique components and the larger side has any number. More generally it suffices that the sum of squared relative component sizes on the smaller side be at least 8/25. The components of both sides must still be balanced bicliques.

## Concentration and parity

Write x and b for the smaller and larger side masses. Within each side use a probability vector of its component masses, denoted by w and v respectively. For either vector put Q=Σv_j² or Σw_i² as appropriate. By the [one-side omission estimate](COMPONENT_PARITIES.md), the larger-side vector already settles the result if Q≤8/25, since β≤xbQ/4. If the sides have equal size, either side may play that role. For the remaining argument assume both squared sums are at least 8/25. Three or fewer components imply that threshold by Cauchy–Schwarz.

Between components i,j let u_ij be the crossing edge fraction and T_ij the even-parity edge fraction minus the odd-parity edge fraction, in product units for that component pair. Put t_ij=2|T_ij|. These numbers lie in [0,1]. The [two-component inequality](BICLIQUE_CUTS.md) implies

    u_ij ≤ (2−sqrt(3)) + [1/2−(2−sqrt(3))] t_ij
         ≤ 0.268 + 0.232 t_ij.

The last replacement increases the intercept while fixing the value at t_ij=1.

## Three rules to orient the two sides

Choosing one color from each component always makes a half and incurs zero internal cost. If the choices are signs σ_i and ε_j, average with their simultaneous reversal. The crossing contribution in global units is xb/4 times the weighted mean of u_ij+σ_i ε_j T_ij.

Take independent fair signs on one side, ranking its components by decreasing mass. Each component on the opposite side can choose its own sign in response. One rule negates the fair sign on the largest component multiplied by its parity sign sgn(T_ij). This subtracts |T_ij| on that component in expectation and zero on the rest. A second rule negates the majority of the three similarly signed fair choices on the three largest components. Each of these three choices has correlation 1/2 with their majority, so the expected subtraction coefficient is (1/2,1/2,1/2,0,…) on that side. Use either parity sign at T_ij=0. Add dummy components of zero mass when the list is short. Both rules can be used with the roles of the sides exchanged.

Mix these rules before choosing any signs. If their resulting coefficients are h_i on one side and k_j on the other, the weighted mean after averaging is at most

    0.268 + Σ_ij w_i v_j [0.232−(h_i+k_j)/2]_+.

Indeed 0≤t_ij≤1. The following three pairs of coefficient lists are available, as are their transposes. In each list all later entries are zero.

| Coefficients on one side | Coefficients on the other | Mixture |
|---|---|---|
| (.464,.464,.464) | (.072,0,0) | Majority with probability .928, single with .072 on the other side |
| (.464,.464,.464) | (.036,.036,.036) | Majority on the respective sides with probabilities .928 and .072 |
| (.464,.072,.072) | (.464,0,0) | Single and majority on the first side with probabilities .392 and .144, single on the other with .464 |

It suffices to show that the positive-part sum is at most .052 for one of these six choices. Then the half costs at most xb(.268+.052)/4≤1/50.

## Cover of the component masses

Write a for the largest component mass on one side and c for the sum of the three largest. Define A,C on the other side. Multiplying the six positive-part sums by 1000 gives the following three functions and their transposes.

    (1−c)(232−36A),
    (1−c)(232−18C),
    (1−A)[232(1−a)−36(c−a)].

All are nonincreasing in every displayed mass coordinate on the feasible region. For the last expression its bracket is 232−196a−36c≥0. Only lower bounds on a,c,A,C are needed.

Here is an exact finite cover even when the number of components is unbounded. Use N=2500 and sort masses v₁≥v₂≥v₃≥… . Put i,j,k for the integer floors of N times the three leading masses, padded with zeros. Since every tail mass is at most v₃,

    Q ≤ v₁²+v₂²+v₃(1−v₁−v₂)
      ≤ [(i+1)²+(j+1)²+(k+1)(N−i−j)]/N².

Enumerate i,j in their possible ranges. Find the smallest integer k≥0 satisfying the necessary upper-bound comparison to 8/25, discarding it if k>j or i+j+k>N. Each feasible pair of mass coordinates (a,c) dominates one of the resulting lower bounds (i,i+j+k)/N. Keeping only the lowest second coordinate for each first coordinate and deleting dominated pairs preserves coverage.

Run `python3 check_component_balance.py`. The checker constructs **403** lower-bound pairs, tries all unordered pairs with repetition, and takes the better of the six exact integer expressions. After division by 1000N² the largest minimum is **2538343/48828125 < 13/250**. This is precisely the required .052 comparison. The finite cover proves the result for all real component-size distributions, without a component-count limit.
