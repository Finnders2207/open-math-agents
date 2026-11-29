# Two degree conditions that improve the unrestricted sparse-half estimate

Let β be the minimum number of edges in a floor-sized half of an n-vertex triangle-free graph, divided by n². The following bounds hold.

* If the maximum degree is at least 7n/20, then β≤0.02483.
* If some maximum cut has the larger side's average **total graph degree** at most the overall average, then β≤0.024845. This includes every regular graph, and applies to irregular graphs satisfying the same one-sided comparison.

For the first result write ρ=2e(G)/n², Δ for the maximum degree divided by n, and R=3197/10000. Mix the original uniform vertex measure with mass λ at a maximum-degree vertex, keeping total mass one. The new ordered edge density is (1−λ)²ρ+2λ(1−λ)Δ. Every cut retains at least (1−λ)² times the original minimum internal edge mass. As in [the interpolation lemma](DENSITY_INTERPOLATION.md), use rational blow-ups and a limit at a strict threshold. With λ=27/1000 and Δ≥7/20, use cut budget 2/47 up to density (R−2λ(1−λ)7/20)/(1−λ)²=21677/68110. From this threshold through R the cut budget is at most (1/25)/(1−λ)²=40000/946729. Above R the bound 3/125 is already available. Both applications use the Balogh–Clemen–Lidický cut theorem. [Primary source](https://arxiv.org/abs/2103.14179)

For the second result put x=|X|/n, b=1−x, X the smaller side, and q,j the two internal edge counts divided by n², with j on Y. Write C for the crossing mass. Since 2j+C is the sum of the Y degrees in global units and q+j+C=ρ/2, the hypothesis yields

    j−q ≤ (1−2x)ρ/2.

If the cut budget is I and the density ceiling is S, this gives j≤I/2+(1−2x)S/4. Use the two Y-only neighborhood estimates of [the general proof](OPPOSITE.md). The rational checks dispose of the small-size and low-internal-density intervals just as there. In the remaining case the linear neighborhood-removal lemma gives β≤xj/(1−x). Thus, putting A=S/2 and B=S/4−I/2>0,

    β ≤ Ax−Bx/(1−x) = A+B−[A(1−x)+B/(1−x)] ≤ (sqrt(A)−sqrt(B))².

For this result use the edge interpolation with λ=3/100. Up to S₀=(R−λ²/2)/(1−λ²) take (I,S)=(2/47,S₀); up to R take (I,S)=((1/25)/(1−λ)²,R). In both cases (A+B−0.024845)²<4AB. Above R use 3/125. The side hypothesis refers to the original graph; the reweighting is used only to bound the cost of its maximum cut.

Run `python3 degree_shape.py` alongside check_maxcut.py and the four supplied trees. The high-degree calculation repeats the full rectangle check with the changed cut budgets and ceilings. The second calculation needs only the small-size and capped-density trees and the two displayed rational comparisons. The sharp coefficient 0.02 remains open on regular graphs in this argument.
