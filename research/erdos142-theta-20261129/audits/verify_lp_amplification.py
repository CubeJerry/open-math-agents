"""Independent rational replay of the preserved 17-bin amplification data.

This verifies areas and scalar margins. The signed source geometry and the
pairing construction have separate ordinary mathematical audits.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


def overlap(a, b, c, d):
    return max(F(0), min(b, d)-max(a, c))


def main():
    folder = Path(__file__).resolve().parent
    source_path = folder / "lp-source-certificate-audited.json"
    source = json.loads(source_path.read_text())
    data = json.loads((folder / "amplified-lp-source-certificate-audited.json").read_text())
    digest = sha256(source_path.read_bytes()).hexdigest()
    assert digest == data["source_sha256"]
    rectangles = [tuple(map(F, row)) for row in source["rectangles"]]
    assert len(rectangles) == data["source_rectangles"] == 239
    assert all(a < b and c <= d for a, b, c, d in rectangles)
    for i, (a, b, c, d) in enumerate(rectangles):
        for e, f, g, h in rectangles[i+1:]:
            assert min(b, f) <= max(a, e) or min(d, h) <= max(c, g)
    assert max(r[1] for r in rectangles)-min(r[0] for r in rectangles) < 1
    assert max(r[3] for r in rectangles)-min(r[2] for r in rectangles) <= 1

    p, q, w = map(F, data["outer_parameters"])
    r = p+q
    switches = [(2-p-q/2-w)/r, (q/2-w)/r, (1-q/2-w)/r,
                1/(2*p), (1-w)/r]
    assert 0 < switches[0] and switches[-1] < F(1, 2)
    assert all(a < b for a, b in zip(switches, switches[1:]))
    assert 1 < p < 2 and 0 < q < p and w > 0 and 2*w+q-1 >= 0
    base = -(4*p*p+4*p*q+8*p*w-24*p+5*q*q+4*q*w-24*q
             +12*w*w-16*w+16)/(32*r)
    assert base == F(data["base_outer_area"])
    step = F(data["step"])

    def capacity(t):
        assert 0 <= t < switches[0]
        return (p+q/2+w+r*t)/4

    def envelope(t):
        u = 1-2*p*t
        pp = min(u, 2*w+q-1+2*q*t)
        v = 1-2*w-2*q*t
        mm = min(v, p-1+2*p*t)
        return [((1-v)/4, (1+pp)/4), ((-1-mm)/4, (-1+u)/4)]

    def old_section(t):
        u = 1-2*p*t
        pp = min(u, 2*w+q-1+2*q*t)
        v = min(1-2*w-2*q*t, 1-w-q/2+(p-q)*t)
        mm = min(v, p-1+2*p*t)
        return [((1-v)/4, (1+pp)/4), ((-1-mm)/4, (-1+u)/4)]

    def common(fn, left, right):
        return [(max(a, c), min(b, d))
                for (a, b), (c, d) in zip(fn(left), fn(right))]

    gain, prefactor = F(0), F(1)
    seen, margins = set(), []
    for entry in data["bins"]:
        index = entry["index"]
        assert index not in seen
        seen.add(index)
        left, right = F(entry["lower"]), F(entry["upper"])
        assert left == index*step and right == (index+1)*step
        arcs = common(envelope, left, right)
        dx, dy = F(entry["shift_x"]), F(entry["shift_y"])
        joint = sum((overlap(a+dx, b+dx, e, f)*overlap(c+dy, d+dy, g, h)
                     for a, b, c, d in rectangles
                     for e, f in arcs for g, h in arcs), F(0))
        assert joint == F(entry["joint_area"])
        root_bound = F(entry["sqrt_lower_bound"])
        margin = joint-root_bound**2
        assert root_bound > 0 and margin == F(entry["sqrt_margin"]) > 0
        mean = (capacity(left)+capacity(right))/2
        assert mean == F(entry["mean_old_capacity"])
        singleton = sum((max(F(0), b-a)
                         for a, b in common(old_section, left, right)), F(0))
        assert singleton == F(entry["common_single_capacity"])
        assert 0 < singleton < root_bound
        contribution = (right-left)*(root_bound-mean)
        assert contribution == F(entry["base_gain"]) > 0
        gain += contribution
        prefactor *= singleton/root_bound
        margins.append(margin)
    assert len(seen) == data["selected_bin_count"] == 17
    assert gain == F(data["rational_base_gain"])
    assert base+gain == F(data["rational_effective_base"])
    assert prefactor == F(data["prefactor"])
    target = F(data["clean_rho_target"])
    assert base+gain-target == F(data["margin_to_clean_target"]) > F(100, 10**12)
    assert 0 < 17-28*target and (17-28*target)**2 < 72

    safe_base = base+gain-F(100, 10**12)
    eta = safe_base/target-1
    dimension_count = 2**28
    term, partial = F(1), F(1)
    for k in range(1, 17):
        term *= (dimension_count-k+1)*eta/k
        partial += term
    assert partial > 2**17

    output = {
        "status": "PASS: independently recomputed all 17 exact bin areas and bounds",
        "source_sha256": digest,
        "rectangles": len(rectangles), "bins": len(seen),
        "base_area": str(base), "base_gain": str(gain),
        "effective_base": str(base+gain), "target": str(target),
        "target_margin": str(base+gain-target),
        "minimum_square_margin": str(min(margins)),
        "uniform_effective_base_loss_allowance": "1/10000000000",
        "explicit_even_d": dimension_count,
        "partial_binomial_lower_bound_decimal": float(partial),
        "parity_penalty_denominator": 2**17,
    }
    (folder / "lp-amplification-independent-audit.json").write_text(
        json.dumps(output, indent=2)+"\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
