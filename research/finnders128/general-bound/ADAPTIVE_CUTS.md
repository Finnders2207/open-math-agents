# Optimizing the sparse-half inequality separately at each cut imbalance

This proof extends the exact density range in [the preceding certificate](BOUNDARY_REPLACEMENT.md). Let T=1/50, let ρ=2e/n²≤u, and suppose a triangle-free graph has no fractional half of cost at most Tn². In a cut let J denote the sum of the internal edge masses divided by n², h the excess of the larger side over one half, and r=1/2+h.

For every k with positive gₖ=(8T−(1−(k−1)/k²)/k)/(k−1), the [equitable-partition lemma](EQUITABLE_PARTITION.md) and the two complementary trials of the preceding proof give

    2J > 4T−2(u−8T)h+16Th² + 2gₖ(1+2h)² r²v,
    r²v = h/2 − r² {kh/r}(1−{kh/r})/k.

The positive factor (1+2h)² measures the improvement after intersecting the two linear bounds on the cost. Different k are allowed at different imbalances. For a real z and any integer j, {z}(1−{z}) is bounded above by both 1/4 and |z−j|. On a closed interval [l,b] for h take j to be a nearest integer to k times the midpoint divided by one half plus the midpoint. With R=1/2+b the loss from h/2 is at most

    min(R²/(4k), R max(|kl−j(1/2+l)|, |kb−jR|)/k).

This uses only endpoint bounds for the absolute value of an affine function. It gives a rational lower bound on r²v throughout the interval, and zero is also a lower bound. Take the best resulting gain over 6≤k≤30 and denote it by G. For any B≤16T, throughout that interval

    2J−Bh² > 4T−2(u−8T)b+(16T−B)l²+G.

Divide [0,1/2] into 2048 equal closed intervals and take the smallest of the right sides. This gives the intercept for the rooted inequality 2J>A+Bh². The checker computes every bound in rational arithmetic. Its anchor parameter a>0 selects B=16T−(u−8T)/a. The slope-zero option takes B=0. For the two vertices sampled outside a root pattern, the expectation of one quarter of the product of their two side signs equals h². The remaining averaging and positive-square steps are in [the labeled-graph proof](ROOTED_DENSITY_CERTIFICATE.md).

The three new certificates each use 107 positive terms. Together with the preceding certificates through 473/2500, they prove that every finite triangle-free graph of ordered density at most **191/1000 = 0.191** has a set of ⌊n/2⌋ vertices spanning at most n²/50 edges. Each interval was replayed on all 133,501 labeled triangle-free graphs on seven positions. The intervals run from 0.1892 to [0.1895](cone-7-379-2000.json), then to [0.1900](cone-7-19-100.json), then to [0.1910](cone-7-191-1000.json). The [checker](check_adaptive_flags.py) uses [exact rational bounds](adaptive_partition_rows.py) and standard Python.

    python3 check_adaptive_flags.py cone-7-379-2000.json cone-7-19-100.json cone-7-191-1000.json
