"""Discharge each degree cap and replay the adjacent exact certificates."""
import json
from fractions import Fraction as F
from pathlib import Path

from check_capped_flags import verify


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    folder = Path(__file__).resolve().parent
    lower = F(191, 1000)
    target = F(1, 50)
    for name, parts in [
        ("general-1911_10000.json", 0),
        ("general-957_5000.json", 0),
        ("general-3831_20000.json", 10),
    ]:
        path = folder / name
        with path.open() as src:
            data = json.load(src)
        assert F(data["lo"]) == lower
        upper, cap = F(data["hi"]), F(data["cap"])
        assert 0 < cap < F(1, 2) and lower < upper
        remaining = 1 - cap
        marginal = 1 / (2 * remaining)
        margin = 4 * target * remaining**2 - (1 - 2 * cap) * upper / 2
        if parts:
            fractional = (parts * marginal) % 1
            variance = marginal * (1 - marginal) - fractional * (1 - fractional) / parts
            internal_bound = 1 - F(parts - 1, parts**2)
            gain = (8 * target - internal_bound / parts) / (parts - 1)
            assert variance >= 0 and gain > 0
            margin += 2 * remaining**4 * variance * gain
        assert margin >= 0
        verify(path)
        print("Independent-set exclusion margin:", margin)
        lower = upper
    assert lower == F(3831, 20000)


if __name__ == "__main__":
    main()
