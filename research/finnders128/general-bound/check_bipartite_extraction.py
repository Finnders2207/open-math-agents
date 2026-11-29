"""Cover all divisions of a large bipartite induced subgraph into two colors."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

from check_independent_extraction import check_certificate, check_stages


def verify(path):
    path = Path(path)
    data = json.loads(path.read_text())
    upper,mass = F(data['upper']),F(data['mass'])
    assert 0 < mass <= 1
    single = path.with_name('extract-'+str(upper).replace('/','_')+'.json')
    hi,cap,tolerance = check_certificate(single,True)
    assert hi >= upper
    reach = mass/2
    for proof in data['cases']:
        hi, a, margin = check_stages(proof,2,True)
        b = F(proof['sizes'][1])
        assert hi >= upper and a <= reach < mass-b
        reach = mass-b
        tolerance = min(tolerance,margin)
    assert reach >= cap
    return upper,mass,tolerance


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for filename in sys.argv[1:]:
        print(filename,*verify(filename))
