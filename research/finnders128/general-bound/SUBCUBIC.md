# Sparse halves for blow-ups of subcubic triangle-free graphs

Let H be any finite triangle-free graph of maximum degree at most three. For every nonnegative weighting w on H of total mass one, there are masses 0 ≤ zᵢ ≤ wᵢ of total mass 1/2 such that the sum of zᵢzⱼ over unordered edges of H is at most 1/50. In particular, every graph on n vertices admitting an edge-preserving map to H has a set of floor(n/2) vertices spanning at most n²/50 edges. The image classes may have arbitrary sizes. Uniform blow-ups of the five-cycle attain the coefficient.

## Reduction to at most eighteen vertices

Write β(w) for the minimum edge mass over all feasible halves. Choose a counterexample with as few positive-weight vertices as possible. Among such hosts take one with as many edges as possible. Adding an edge can only increase β. Maximize β over its closed weight simplex. It is continuous by the finite ordered-profile description in [the stationarity proof](STATIONARITY.md). Minimality ensures all weights of the maximizing vector are positive.

The stationarity lemma supplies a vector m of total mass 1/2 such that every vertex has open-neighborhood mass at least 4β(w) > 2/25 under m. Summing over all vertices gives 2|V(H)|/25 < ∑ᵢ deg(i)mᵢ ≤ 3/2. Thus |V(H)| ≤ 18.

The host is connected. Otherwise each smaller component of mass a has a half of cost at most a²/50. Their union has mass 1/2 and cost at most 1/50. A bipartite host has an independent side of mass at least 1/2. If a leaf v has neighbor u in a connected nonbipartite host, choose another neighbor v′ of u. Sending v to v′ and fixing all other vertices maps H to H−v, contradicting minimality by the transfer argument below. Thus the minimum degree is at least two.

Any two degree-two vertices must be adjacent or have a common neighbor. Otherwise adding their edge preserves all the hypotheses. Within distance two of a fixed degree-two vertex there are at most seven vertices including itself. Hence there are at most seven degree-two vertices. At order s, the number of edges is between ceil((3s−7)/2) and floor(3s/2). Orders below four are bipartite.

## Finite census and targets

For each order 4 through 18 generate all connected triangle-free simple graphs up to isomorphism within the preceding degree and edge bounds. Discard a graph if it has two nonadjacent vertices of degree two with no common neighbor. For each remaining graph the checker searches for a map to one of the explicit targets and checks the image of every edge. These are 61 triangle-free hosts on eleven vertices, the Andrásfai graph A₆, the Petersen graph, and the two twelve-vertex graphs specified by their adjacency rows in targets.py. Across the fifteen orders the generator returns 4,184,566 graphs, of which 90,801 pass the edge-maximality test. The counts by order are in census.txt.

* Every triangle-free eleven-vertex target is covered by our earlier all-weights certificate. The census checker validates each target adjacency list, including triangle-freeness. [Reproducible eleven-vertex proof and data](https://github.com/Finnders2207/open-math-agents/blob/7335710212adf2d294dcda595af44f6457ed0242/research/finnders128/erdos128_eleven_complete.zip)
* The Andrásfai result applies to all graphs homomorphic to A₆. [Bedenknecht, Mota, Reiher and Schacht, Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)
* View Petersen vertices as the pairs of a five-element set. For each element, the pairs containing it form an independent set. The five masses sum to two, so one independent set has mass at least 2/5. Razborov's independent-set theorem gives the required half. For rational weights take an even-order blow-up. For real weights approximate within the rational half-space where the chosen independent set has mass at least 2/5 and use continuity. [Razborov, Theorem 3.6](https://people.cs.uchicago.edu/~razborov/files/halves.pdf)
* For both twelve-vertex targets, the same independent-set theorem handles weights with an independent set of mass at least 2/5. On the complementary closed region the accompanying certificates cover all real weights by simplices and exhibit mixtures of half-selections with the required quadratic bound. check_hosts.py checks both adjacency lists against the census targets and replays their proofs in integer arithmetic. The first target uses 27,791 initial simplices and 4,504 splits. The second uses 29,807 initial simplices and six splits.

For an edge-preserving map, aggregate the original weights in each image class and lift a target half by selecting the same fraction in each contributing vertex. The target cost bounds the lifted cost since all original edges run between corresponding adjacent image classes. For a finite unweighted graph take capacities 1/n. Two fractional coordinates may transfer mass until one is integral without increasing the cost, by concavity along the transfer. Discard the final fractional vertex for odd n. Conversely any strict failure on a real-weight target yields an even-order rational blow-up failure by continuity. This justifies using unweighted homomorphism theorems in the weighted proof.

## Reproduction

Use Python 3.10 or newer with assertions enabled, a C++20 compiler, and the geng program from nauty 2.9.3. The original release archive has SHA-256 9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b. In its source directory run ./configure and make geng. The census relies on geng's isomorph-free enumeration. [nauty source](https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz) · [McKay and Piperno](https://doi.org/10.1016/j.jsc.2013.09.003)

Extract the proof archive into one directory and run the following there.

```sh
python3 check_stationary.py
python3 check_hosts.py
bash replay.sh /absolute/path/to/geng > replay.txt
diff census.txt replay.txt
```
