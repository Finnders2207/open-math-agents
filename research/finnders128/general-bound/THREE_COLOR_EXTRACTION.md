# Three-colorable induced subgraphs in a possible counterexample

A triangle-free graph of ordered density at most 0.194 with a three-colorable induced subgraph covering at least 62% of its vertices has a half spanning at most n²/50 edges. Two additional ceilings follow from the same calculation.

| Ordered density at most | Sufficient three-color coverage | Exact class-size cases |
|---|---|---|
| 0.194 | 0.62 | [680 cases](threecore-97_500-31_50.json) |
| 0.195 | 0.64 | [122 cases](threecore-39_200-16_25.json) |
| 0.200 | 0.70 | [294 cases](threecore-1_5-7_10.json) |

To check the argument, suppose every half exceeds the target. Write M for the required coverage. Trim the classes to combined mass M, splitting vertices into independent twins when needed. Write A≥B≥C for the resulting class sizes. The [independence](INDEPENDENT_EXTRACTION.md) and [bipartite](BIPARTITE_EXTRACTION.md) bounds give A below a cap and A+B below a cap U. Cover A from M/3 to its cap by closed intervals [a,a′]. Then (M−a′)/2≤B≤min(a′,U−a). Subdivide this interval into [b,b′]. The three classes in the cell have simultaneous lower bounds a, b, M−min(a′+b′,U). Trim to these sizes and start the block calculation with the three disjoint classes. Each certificate uses the rational extraction and final half-cost inequalities from the single-class proof. The [checker](check_three_color_extraction.py) reconstructs every cell and replays both prerequisite bounds and the witness in each cell. It also checks the positive error margins for edges inside the starting classes.

```
python3 check_three_color_extraction.py threecore-97_500-31_50.json threecore-39_200-16_25.json threecore-1_5-7_10.json
```
