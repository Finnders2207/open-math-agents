# The sharp sparse-half constant for four-colorable graphs

Every four-colorable graph with n vertices and e edges has a set of floor(n/2) vertices spanning at most

    κ e,       κ=(4−2√3)/3 ≈ 0.1786328.

The coefficient is best possible even in the limit of large simple graphs. For triangle-free four-colorable graphs this proves the sparse-half target n²/50 through ordered density 2e/n²≤3(2+√3)/50 ≈ 0.223923. Sharpness of the coefficient here concerns the class of all four-colorable graphs. The [previous four-color argument](FOUR_COLOR_HALVES.md) gave 2/11 and the candidate sharp example.

## Upper bound

Use vertex mass one, unordered edge costs in units of n², total cost E and minimum fractional half cost β. Transfer mass between two fractional vertices and take the cheaper endpoint. The cost is concave in that transfer. Repetition and dropping any last fractional coordinate gives a set of floor(n/2) vertices with cost at most β. An independent set of mass at least 1/2 already settles the assertion, so assume there is none.

Split the four colors into two pairs. Write L for the larger union, m for its mass, and j and h for the edge masses inside L and its complement. We have 1/2≤m<1. Each of the two colors in L has mass at least m−1/2, because the other has mass less than 1/2. Remove exactly m−1/2 from one color in L, choosing the color with probability equal to its mass divided by m and removing a uniform fraction of its vertices. This is a fractional half. Put c=1/(2m). Every vertex of L has mean selection c, and at least one endpoint of every edge inside L is fully retained. Hence the expected cost inside L is

    (2c−1)j = ((1−m)/m)j ≥ β.                              (1)

Crucially, the removed part is independent in every outcome. The complementary half thus pays exactly h inside the smaller union, zero among the removed vertices, and expected cost (1−c)(E−j−h) on crossing edges. Mix the first half and the complementary half with probabilities 1−c and c respectively. Each outcome costs at least β, giving

    β ≤ (1−c)(2c−1)j + c[h+(1−c)(E−j−h)]
      = c²h+c(1−c)E−(1−c)²j.

Thus h≥4m²β−(2m−1)E+(2m−1)²j. Substituting (1) gives

    j+h ≥ 2mβ/(1−m)−(2m−1)E.                              (2)

There are three splits, and each edge is internal in exactly one. Some split has j+h≤E/3. Equation (2) on that split gives, when E>0,

    β/E ≤ (m−1/3)(1−m)/m = 4/3−m−1/(3m) ≤ 4/3−2/√3 = κ.

The last inequality is the arithmetic–geometric mean inequality; equality in this step occurs at m=1/√3. The zero-edge case is immediate.

## Sharpness in finite simple graphs

Take three independent classes of mass a=1/(2√3) and one of mass b=1−3a. Between every pair of large classes put constant edge density one, giving pair mass X=a². Between the small class and each large class put constant density Y/(ab), with Y=X/(1+√3). This is feasible: Y/(ab)=(3+√3)/6 is between zero and one. The total unordered edge mass is 3(X+Y).

In this weighted model only the total selected mass in each class affects the cost. Transferring selected mass between two partial classes makes the cost concave, so a minimum half has at most one partial class. Put r=√3−1. If the small class is omitted, take one large class and fraction r of another, paying rX. If the small class is full, take one large class and fraction 1−r of another, paying Y+(1−r)(X+Y). The small class cannot be partial at an extreme half since a+b<1/2<2a. These are all cases up to permutation. The two costs agree, and dividing by 3(X+Y) gives κ.

For finite graphs round the class sizes within a bounded number of vertices. Keep all large–large edges and include each large–small edge independently with probability (3+√3)/6. For any fixed subset the random edge count differs from its expectation by at most n^(7/4) except with probability at most 2 exp(−2n^(3/2)), by the bounded independent sum estimate and at most n² random edges. A union bound over the 2^n subsets gives simultaneous error o(n²), including for the full graph. The normalized expected costs differ from those of the weighted model by O(1/n) uniformly after correcting the rounded class sizes and half mass. Thus there exist finite four-colorable simple graphs whose minimum half cost divided by their total edge count tends to κ.

[Exact algebra and finite checks](check_sharp_four_color.py)
