# Sparse halves from three independent color classes

Suppose a triangle-free graph admits a proper three-coloring. Then some floor(n/2) vertices span at most e(G)/6 edges. In particular the conjectured n²/50 bound holds through ordered density 2e(G)/n²=6/25=0.24. The argument below actually works on any three-colorable graph. It gives a stronger bound for specified class sizes, even above density 0.24.

Write a,b,c for the class sizes divided by n, and measure edges in units of n². If any class has mass at least 1/2, it supplies an independent half. Otherwise all three pairwise sums exceed 1/2. For a given pair let x≥y be the two class masses and j their edge mass. Take the entire larger class and a uniform fraction (1/2−x)/y of the smaller one. This is a half of cost j(1/2−x)/y. Fractional halves round down to integral floor-sized subsets by transferring mass between two fractional coordinates without increasing the cost.

Let β be the minimum fractional cost. The three choices yield

    e(G)/n² ≥ β Σ_pairs y/(1/2−x).

Writing m=x+y and δ=x−y gives y/(1/2−x)=(m−δ)/(1−m−δ)≥m/(1−m), since m≥1/2. For each pair, 1−m is the mass of the omitted class. The sum is therefore at least 1/a+1/b+1/c−3≥6, proving β≤e(G)/(6n²). This constant is sharp among general three-colorable graphs: for three equal independent parts with every interclass edge present, a minimum half uses one full class and half of a second. Triangle-freeness rules out that particular sharpness example.

For example, class proportions 39%, 35% and 26% give a denominator 35/11+26/11+26/15=1201/165. They guarantee the sharp Erdős target whenever 2e(G)/n²≤1201/4125, about 0.29115. The [short exact check](check_three_color_halves.py) verifies the pair and sum inequalities on rational class sizes.

## An induced three-colorable subgraph is enough

Let the three independent sets cover mass s≤1. Assume each pair has total mass at least 1/2 and each individual class has mass less than 1/2. Write E for the number of edges within their union. The same three choices work in the original graph. Since the three pair masses sum to 2s, convexity of m/(1−m) gives

    β ≤ (E/n²)(3−2s)/(6s).

For a triangle-free graph the pair-mass condition is automatic if s≥0.9 and the largest independent set has mass below 0.4. Razborov proves the conjecture itself when an independent set has mass at least 0.4. Thus whenever at least 95% of the vertices induce a three-colorable graph, the sharp target holds through ordered density 57/275, about 0.20727, by setting s=19/20 and using E≤e(G). The actual class sizes and the edge count inside their union can give a stronger conclusion. [Razborov, Corollary 3.7](https://arxiv.org/abs/2104.09406)
