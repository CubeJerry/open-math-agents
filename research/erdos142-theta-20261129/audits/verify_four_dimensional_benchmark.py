"""Exact replay of the audited 4D benchmark; not a Lean proof."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
GEOMETRY = ROOT / "analysis-asymptotic" / "round3"
sys.path.insert(0, str(GEOMETRY))
from exact_product_fiber import (area, envelope_arcs, fiber_area, full_signed,
                                 intersection, section_capacity)


def shoelace(poly):
    return abs(sum(x*v-u*y for (x, y), (u, v)
                   in zip(poly, poly[1:]+poly[:1]))) / 2


def check_disjoint(polygons):
    for i, polygon in enumerate(polygons):
        for other in polygons[i+1:]:
            assert area(intersection(polygon, other)) == 0


def main():
    preliminary = json.loads((GEOMETRY / "exact-product-fiber.json").read_text())
    polygons = [[tuple(F(v) for v in xy) for xy in polygon]
                for polygon in preliminary["pieces"]]
    preliminary_area = sum(map(shoelace, polygons), F(0))
    assert preliminary_area == F(2623233, 12845056)
    assert preliminary_area-F(625, 3136) == F(63233, 12845056)
    check_disjoint(polygons)

    r = F(53033, 25000)
    p, q, w = (5*r-2)/7, 2*(r+1)/7, (5-2*r)/7
    delta = F(1, 350)
    source = full_signed(F(3, 8), F(3, 2), F(49, 64))
    translation = F(39, 128), F(7, 32)
    first = envelope_arcs(F(0), p, q, w)
    last = envelope_arcs(delta, p, q, w)
    common = [(max(x[0], y[0]), min(x[1], y[1]))
              for x, y in zip(first, last)]
    joint_area, pieces = fiber_area(source, translation, common, common)
    assert joint_area == F(47285699727416827, 235200000000000000)
    assert joint_area == sum(map(shoelace, pieces), F(0))
    check_disjoint(pieces)

    base_area = sum(map(area, full_signed(p, q, w)), F(0))
    assert base_area == F(5644513411, 18561550000)
    assert section_capacity(F(0), p, q, w) == q/2
    assert section_capacity(delta, p, q, w) == q/2+r*delta/4
    old_patch_volume = (q*delta/2+r*delta**2/8)**2
    gain = delta**2*joint_area-old_patch_volume
    assert gain == F(72397615784591, 5762400000000000000000)
    volume = base_area**2+gain
    target = F(30409711, 100000000)
    margin = volume-target**2
    assert margin > F(100, 10**12)
    assert 0 < 17-28*target
    assert (17-28*target)**2 < 72

    output = {
        "status": "PASS: exact rational arithmetic; ordinary geometry audit separate",
        "outer_parameters": [str(v) for v in (p, q, w)],
        "delta": str(delta),
        "common_arcs": [[str(v) for v in arc] for arc in common],
        "source_parameters": ["3/8", "3/2", "49/64"],
        "translation": [str(v) for v in translation],
        "base_area": str(base_area),
        "joint_fiber_area": str(joint_area),
        "volume_gain": str(gain),
        "limiting_volume": str(volume),
        "effective_density_target": str(target),
        "volume_margin": str(margin),
        "radical_comparison_margin": str(72-(17-28*target)**2),
        "common_fiber_pieces": [[[str(v) for v in xy] for xy in polygon]
                                for polygon in pieces],
    }
    certificate = Path(__file__).with_name("four-dimensional-benchmark-certificate.json")
    certificate.write_text(json.dumps(output, indent=2)+"\n")
    print(json.dumps({key: value for key, value in output.items()
                      if key != "common_fiber_pieces"}, indent=2))


if __name__ == "__main__":
    main()
