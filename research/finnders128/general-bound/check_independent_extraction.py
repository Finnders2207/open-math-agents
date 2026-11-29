"""Replay disjoint independent-set extraction with rational block edge counts."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import sys

from partition_potential import universal_bound


def check_certificate(path, report_tolerance=False):
    return check_stages(json.loads(Path(path).read_text()), 1, report_tolerance)


def check_stages(data, initial, report_tolerance=False):
    upper = F(data["upper"])
    sizes = list(map(F, data["sizes"]))
    assert 0 < upper <= F(1, 2) and sizes and all(a > 0 for a in sizes)
    assert sum(sizes) < 1 and 1 <= initial <= len(sizes)
    assert len(data["steps"]) == len(sizes)-initial+1
    assert universal_bound() <= F(35, 48)
    margins = []
    tolerances = []
    for count, terms in enumerate(data["steps"], initial):
        masses = sizes[:count] + [1 - sum(sizes[:count])]
        rest = masses[-1]
        next_size = sizes[count] if count < len(sizes) else F(1)
        pairs = list(combinations(range(count + 1), 2)) + [(count, count)]
        coefficients = dict.fromkeys(pairs, 0)
        constant = F(0)
        initial_internal = [F(0)]*initial
        total_weight = 0
        for spec, weight in terms:
            assert type(weight) is int and weight > 0
            total_weight += weight
            if spec == ["density"]:
                for i in range(initial):
                    initial_internal[i] += weight
                for pair in pairs:
                    coefficients[pair] += weight
                constant -= weight * upper / 2
            elif spec[0] == "triangle":
                indices = spec[1:]
                assert len(indices) == 3 and sorted(indices) == indices
                assert all(0 <= index <= count for index in indices)
                assert indices[0] < indices[1] and (indices[1] < indices[2] or indices[2] == count)
                for i,j in combinations(indices, 2):
                    coefficients[i,j] += F(weight*(2 if i == j else 1), masses[i]*masses[j])
                constant -= 2*weight
            elif spec[0] in ("layer", "complement"):
                from neighborhood_deletion import supported_cost
                kind, mask, numerator, *part_counts = spec
                assert 0 <= mask < 1 << count and 0 <= numerator <= 12
                f = [F((mask >> i) & 1) for i in range(count)] + [F(numerator, 12)]
                r = sum(x*y for x,y in zip(masses, f))
                assert F(1,2) <= r <= 1
                if kind == "layer":
                    assert not part_counts
                    constant += weight*supported_cost(r)
                    def coefficient(i, j):
                        return -f[i]*f[j]
                else:
                    k, = part_counts
                    assert type(k) is int and k >= 3
                    c = 1/(2*r)
                    rem = (k*c) % 1
                    v = (c*(1-c)-rem*(1-rem)/k)/(k-1)
                    h = r-F(1,2)
                    bound = F(1,2) if k == 3 else F(35,48)
                    constant += weight*(2*r/50-v*r**3*bound/k)
                    def coefficient(i, j):
                        return -(1-f[i])*(1-f[j])-2*h+(h/r+2*r*v)*f[i]*f[j]
                for i,j in pairs:
                    coefficients[i,j] += weight*coefficient(i,j)
                for i in range(initial):
                    initial_internal[i] += weight*coefficient(i,i)
            elif spec[0] == "degree":
                index, = spec[1:]
                assert 0 <= index <= count
                coefficients[index, count] += weight * (2 if index == count else 1)
                constant -= weight * next_size * masses[index]
            else:
                kind, mask, free, location, parts = spec
                assert kind == "half" and 0 <= mask < 1 << count
                selected = [F((mask >> i) & 1) for i in range(count)]
                missing = F(1, 2) - sum(a * f for a, f in zip(masses, selected))
                if free == -1:
                    assert location == "fill"
                    z = missing / rest
                else:
                    assert 0 <= free < count and not selected[free]
                    if location == "low":
                        z = max(F(0), (missing - masses[free]) / rest)
                    elif location == "high":
                        z = min(F(1), missing / rest)
                    else:
                        z = F(location)
                    selected[free] = (missing - rest * z) / masses[free]
                selected.append(z)
                for i in range(initial):
                    initial_internal[i] -= weight * selected[i]**2
                assert all(0 <= f <= 1 for f in selected)
                assert sum(a * f for a, f in zip(masses, selected)) == F(1, 2)
                for i, j in pairs:
                    coefficients[i, j] -= weight * selected[i] * selected[j]
                constant += F(weight, 50)
                if parts:
                    assert type(parts) is int and parts >= 2
                    rem = (parts * z) % 1
                    variance = z * (1 - z) - rem * (1 - rem) / parts
                    factor = weight * variance / (parts - 1)
                    bound = F(1, 2) if parts == 3 else F(35, 48)
                    coefficients[count, count] += factor
                    constant -= factor * bound * rest**2 / (2 * parts)
        # Minimize the combined left side on the box of feasible edge masses.
        # A positive minimum contradicts the assumed nonpositive inequalities.
        minimum = constant
        for (i, j), value in coefficients.items():
            capacity = masses[i] * masses[j]
            if i == j:
                capacity /= 4
            minimum += min(0, value) * capacity
        assert total_weight > 0 and minimum > 0, (count, minimum)
        margins.append(minimum / total_weight)
        least = min(initial_internal)
        if least < 0:
            tolerances.append(minimum / (-least))
    if report_tolerance:
        return upper, sizes[0], min(tolerances, default=F(1))
    return upper, sizes[0], margins


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for filename in sys.argv[1:]:
        upper, cap, margins = check_certificate(filename)
        print(filename, "density", upper, "independence <", cap,
              "steps", len(margins), "minimum margin", min(margins),
              "core edge tolerance (strict)", check_certificate(filename, True)[2])
