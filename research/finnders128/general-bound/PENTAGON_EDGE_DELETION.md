# Adding arbitrary edges to a pentagon-homomorphic graph

If a triangle-free graph on n vertices can be made homomorphic to the five-cycle by deleting at most n²/5800 edges, it has a set of floor(n/2) vertices spanning at most n²/50 edges. All permitted edges of the pentagon partition may be missing. The deleted edges may be distributed across the entire graph. This gives an explicit edit tolerance for the pentagon case.

Fix a pentagon labelling of the spanning subgraph obtained after the edge deletions. Let b=1/5800, let x_i be the five class masses, and let s be the largest mass of two nonconsecutive classes together. The wrong edges, whose labels are not consecutive, have total mass at most b. Write T for the complete pentagon template on the same classes, in units with total vertex mass one. Any fractional half on T costs at most b extra on G.

Put δ=20b/3. If s≥1/2, take a half from the two classes realizing s, at cost at most b on G. For 2/5+δ≤s<1/2 take those two classes in full. Every class has mass at least 1−2s because the other four split into two nonconsecutive pairs. The remaining 1/2−s can therefore be taken from either of the two labels adjacent to only one full class. Choose the one adjacent to the smaller full class. Its template cost is at most s(1/2−s)/2. At s=2/5+u this equals 1/50−3u/20−u²/2, which gives the result after adding b.

It remains to consider s≤2/5+δ. Every class has mass at least p=1/5−2δ. Pairing it with a nonconsecutive class of mass at least p gives the upper bound P=1/5+3δ. Use the ten pentagon trials that take a nonconsecutive pair in full and fill from a class adjacent to exactly one full class. If U is the combined full mass, its mean is 2/5. The mean template cost is 1/50−Var(U)/2. The partial inclusion fraction lies between l=(1/10−δ)/P and h=(1/2−2p)/p, with 0<l≤h<1. Each missing permitted edge saves at least A=l/5 in expectation. Each wrong edge costs at most S=(2+h²)/5, since an equal-label pair is used fully in four trials and partially in two, while distinct incompatible labels have expected product at most (1+h)/5≤S.

Let M be the missing permitted edge mass in G. If AM≥Sb, the trials already prove the conclusion. Otherwise remove the vertices missing at least p/2 neighbour mass from their two permitted classes. Their total mass is at most 4M/p, because the sum of those deficits counts each missing permitted edge twice. Every wrong edge meets this removed set. Indeed the two endpoint labels have a common permitted class of mass at least p, and triangle-freeness makes their neighbourhoods there disjoint. The combined deficit at its two endpoints is therefore at least p. The remaining induced graph maps to the pentagon. The rational parameters satisfy

    4M/p < 4Sb/(pA) < 1/61.

The [vertex-deletion theorem](PENTAGON_VERTEX_DELETION.md) now gives the asserted sparse half. [Exact constants and six-choice box certificate](check_pentagon_deletion.py)
