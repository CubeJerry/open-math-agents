"""Exact finite check of the ordinary-proof sifted-tail counterexample.

Constructs the q=9 Singer set through GF(3^6), then uses only integer
cyclic convolutions and fractions. No numerical optimization or Lean claim.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json


def field_mul(a: int, b: int, modulus: tuple[int, ...]) -> int:
    degree = len(modulus)
    aa, bb = [], []
    for _ in range(degree):
        aa.append(a % 3)
        bb.append(b % 3)
        a //= 3
        b //= 3
    cc = [0] * (2 * degree - 1)
    for i, u in enumerate(aa):
        for j, v in enumerate(bb):
            cc[i + j] = (cc[i + j] + u * v) % 3
    for i in range(2 * degree - 2, degree - 1, -1):
        c = cc[i]
        for j, m in enumerate(modulus):
            cc[i - degree + j] = (cc[i - degree + j] - c * m) % 3
    return sum(c * 3**i for i, c in enumerate(cc[:degree]))


def field_pow(a: int, n: int, modulus: tuple[int, ...]) -> int:
    result = 1
    while n:
        if n & 1:
            result = field_mul(result, a, modulus)
        a = field_mul(a, a, modulus)
        n //= 2
    return result


def field_add(*values: int, degree: int) -> int:
    return sum(sum((a // 3**i) % 3 for a in values) % 3 * 3**i for i in range(degree))


def singer_nine() -> tuple[list[int], tuple[int, ...]]:
    degree = 6
    order = 3**degree - 1
    for modulus in product(range(3), repeat=degree):
        if modulus[0] == 0:
            continue
        if field_pow(3, order, modulus) != 1:
            continue
        if any(field_pow(3, order // prime, modulus) == 1 for prime in (2, 7, 13)):
            continue
        # Order 728 means every nonzero element is a power, so this quotient is a field.
        powers = [field_pow(3, i, modulus) for i in range(order)]
        assert len(set(powers)) == order and 0 not in powers
        q, v = 9, 91
        result = []
        for e in range(v):
            a = powers[e]
            trace = field_add(a, field_pow(a, q, modulus), field_pow(a, q*q, modulus), degree=degree)
            if trace == 0:
                result.append(e)
        assert len(result) == q + 1
        diffs = Counter((a-b) % v for a in result for b in result if a != b)
        assert diffs == Counter({x: 1 for x in range(1, v)})
        return result, modulus
    raise AssertionError("No primitive polynomial found")


def main() -> None:
    singer, polynomial = singer_nine()
    q, m, v, label_mod = 9, 10, 91, 17
    size = label_mod * v
    A = {(h, s) for h in (1, 4) for s in singer} | {(10, -s % v) for s in singer}
    D = {(0, s) for s in singer}
    add = lambda a, b: ((a[0]+b[0]) % label_mod, (a[1]+b[1]) % v)
    sub = lambda a, b: ((a[0]-b[0]) % label_mod, (a[1]-b[1]) % v)
    half = lambda a: ((9*a[0]) % label_mod, (46*a[1]) % v)
    assert len(A) == 3*m and len(D) == m
    assert all(a == b or half(add(a, b)) not in A for a in A for b in A)
    assert {add(a, (-1, 0)) for a in A} & {add(a, (-4, 0)) for a in A} == D

    corr_A = Counter(sub(a, b) for a in A for b in A)
    corr_D = Counter(sub(a, b) for a in D for b in D)
    sums = Counter(add(a, b) for a in A for b in D)
    differences = Counter(sub(a, b) for a in A for b in D)
    T = F(2)
    min_level = min(F(size * corr_A[d], len(A)**2) for d in corr_D)
    assert min_level >= T
    energy = F(size * sum(c*c for c in sums.values()), len(A)**2 * len(D)**2)
    energy2 = F(size * sum(c*c for c in differences.values()), len(A)**2 * len(D)**2)
    ES = F(v, m*m) + F((v-1)*v, m**4)
    assert energy == energy2 == F(17, 3)*ES
    assert energy < 256*T
    p2normsq = F(size * sum(c*c for c in corr_A.values()), len(A)**4)
    assert p2normsq == F(85, 27)*ES
    assert p2normsq > F(33, 32)**2

    K = F(8)
    def tail(table: Counter) -> F:
        return sum(max(F(0), F(size*c, len(A)*len(D))-K*T)
                   * F(size*c, len(A)*len(D)) for c in table.values()) / size
    sum_tail, diff_tail = tail(sums), tail(differences)
    spike_tail = F(17*v, 9*m*m) - K*T/(3*m)
    assert sum_tail == spike_tail
    assert diff_tail == 2*spike_tail
    bad_weight = sum(corr_A[(r, 0)]**2 for r in (3, 14))
    all_weight = sum(c*c for c in corr_A.values())
    posterior = F(bad_weight, all_weight)
    assert posterior == F(2*m, 15*(2*m-1))
    result = {
        "q": q, "singer_set": singer, "primitive_polynomial_low_coefficients": polynomial,
        "group_order": size, "A_size": len(A), "D_size": len(D),
        "minimum_pair_level": str(min_level), "T": str(T),
        "self_energy": str(energy), "Lp_input_squared_p2": str(p2normsq),
        "cutoff_K": str(K), "sum_tail": str(sum_tail), "difference_tail": str(diff_tail),
        "weighted_tuple_bad_probability": str(posterior),
        "status": "all exact finite checks passed",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
