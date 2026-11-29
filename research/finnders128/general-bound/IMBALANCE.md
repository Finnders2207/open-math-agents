# A quantitative tolerance for unequal complementary classes

Let the crossing neighborhoods of a triangle-free graph all have exactly half the opposite part as their size. In each part group the crossing neighborhoods into complementary pairs, allowing one member of a pair to be empty. For pair i let d_i be the absolute difference in the two multiplicities divided by **the full order n**. If Σd_i≤1/2500, summed over the two parts together, some n/2 vertices span at most n²/50 edges.

Complete all allowed internal edges between opposite types, preserving the crossing signs. Create a missing opposite type with weight zero when necessary. This finite signed-type host is triangle-free. Give every type its actual global mass w_i and create symmetrized weights u_i by replacing the two masses in each pair with their mean. Opposite type masses are now equal on both sides. In particular every vertex of positive mass again sees half the opposite mass. The proof in [ORIENTATIONS.md](ORIENTATIONS.md), which uses only weighted averages, produces a half profile for u of cost at most 199/10000.

Write its selected masses as h_i≤u_i and truncate to min(h_i,w_i) for the original capacities. The mass removed is at most Σ(u_i−w_i)_+=Σd_i/2. Restore the missing mass anywhere with spare capacity. While doing so, the increase in cost per unit of restored mass is at most the total selected mass, which is at most 1/2 throughout: indeed the derivative in each coordinate is its selected neighbor mass. Truncating had only lowered the cost. The final normalized cost is therefore at most

    199/10000 + Σd_i/4.

The stated assumption makes this at most 1/50. Selecting the corresponding fractions in the original classes and rounding yields the ordinary vertex half.
