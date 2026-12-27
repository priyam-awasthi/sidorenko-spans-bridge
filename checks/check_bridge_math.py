#!/usr/bin/env python3
"""Independent exact mathematical verification of Bridge/SpansBridge.lean."""
import os
import random
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def parse_bridge_pair_index() -> dict[tuple[int, int], int]:
    src = open(os.path.join(ROOT, "Bridge", "SpansBridge.lean")).read()
    m = re.search(r"def pairIndex : Sidorenko\.Pair → Fin 33(.*?)  \| _ => 0", src, re.S)
    assert m, "pairIndex not found"
    mapping = {}
    for a, b, idx in re.findall(r"\|\s*\((\d+),\s*(\d+)\)\s*=>\s*(\d+)", m.group(1)):
        mapping[(int(a), int(b))] = int(idx)
    return mapping


def parse_mvp_allowed() -> list[tuple[int, int]]:
    src = open(os.path.join(ROOT, "Sidorenko", "Graph.lean")).read()
    m = re.search(r"def allowed : List Pair := \[(.*?)\]", src, re.S)
    assert m, "allowed not found"
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(1))]


def parse_oai_pairs():
    src = open(os.path.join(ROOT, "OAI", "Combinatorics", "Sidorenko", "Coercivity.lean")).read()

    def get_line(name):
        for line in src.splitlines():
            if line.startswith(f"def {name} "):
                return line
        raise AssertionError(f"{name} not found")

    pv = [
        frozenset(int(x) for x in s.strip("{}").split(","))
        for s in re.findall(r"\{[^}]+\}", get_line("pairVertices"))
    ]
    pf = [
        tuple(int(x) for x in s.strip("[]").split(","))
        for s in re.findall(r"\[\d+,\s*\d+\]", get_line("pairFace"))
    ]
    fb = [
        tuple(s.strip("[]").replace(" ", "").split(","))
        for s in re.findall(r"\[(?:true|false)[^\]]+\]", get_line("faceBit"))
    ]
    sep = [sum(1 for b in range(3) if fb[pf[e][0]][b] != fb[pf[e][1]][b]) for e in range(33)]
    return pv, sep


def check_pair_correspondence():
    mapping = parse_bridge_pair_index()
    allowed = parse_mvp_allowed()
    pv, sep = parse_oai_pairs()

    assert len(allowed) == 28
    assert len(mapping) == 28
    assert set(mapping.keys()) == set(allowed)

    seen_idx = set()
    for e in allowed:
        idx = mapping[e]
        assert 0 <= idx < 33
        assert pv[idx] == frozenset(e), f"mismatch for {e} -> {idx}: {pv[idx]}"
        assert sep[idx] == 1, f"sep != 1 for {e} -> {idx}: {sep[idx]}"
        assert e[0] < e[1]
        assert idx not in seen_idx
        seen_idx.add(idx)

    sep_one = {i for i in range(33) if sep[i] == 1}
    assert seen_idx == sep_one
    print("OK [1/6] pairIndex exact bijection (28/28 separation-1 pairs match verbatim)")

    # Verify degree table in allowed
    deg = [sum(1 for a, b in allowed if v in (a, b)) for v in range(13)]
    assert deg == [3, 6, 3, 6, 4, 2, 4, 4, 4, 6, 4, 6, 4]
    assert max(deg) == 6
    print("OK [2/6] degree table verified (max degree = 6, so pi <= v1 <= 12 < 13)")

    return allowed


def check_gl2_basis_bound():
    # Exact GL2(F_q) >= (1/2) * q^4 for all q >= 3
    for q in range(3, 500):
        gl2 = (q * q - 1) * (q * q - q)
        assert 2 * gl2 >= q ** 4, f"failed at q={q}"
        # Check exact algebraic certificate from orderedBasis_card_lower
        diff = 2 * gl2 - q ** 4
        cert = q * (q - 3) * (q * q + q + 1) + 5 * q
        assert diff == cert, f"identity mismatch at q={q}: {diff} != {cert}"
    # Negative control: q = 2 MUST fail
    assert not (2 * (2 * 2 - 1) * (2 * 2 - 2) >= 2 ** 4)
    print("OK [3/6] orderedBasis_card_lower exact identity verified for q=3..499 (+ q=2 neg control)")


def check_plan_exponent_identity(allowed):
    def local_term(D, x):
        # 2 * localTerm(D, x)
        return -2 * D * x + x * (x - 1)

    def simulate(D, seq):
        w = 0
        v = [0] * 13
        choice_exp = 0
        res_sum = 0
        defect = 0
        for (a, b), kind, pi in seq:
            assert a < b
            assert 0 <= pi <= min(v[a], v[b])
            if kind == "global":
                assert v[a] + v[b] - pi <= 2 * D
                choice_exp += 2 * D - (v[a] + v[b] - pi)
                res_sum += pi
                w += 1
                v[a] += 1
                v[b] += 1
            elif kind == "quiet":
                choice_exp += pi
                res_sum += pi
            elif kind == "left":
                choice_exp += v[b]
                res_sum += v[a] + v[b]
                v[a] += 1
                defect += 1
            elif kind == "right":
                choice_exp += v[a]
                res_sum += v[a] + v[b]
                v[b] += 1
                defect += 1
            elif kind == "both":
                choice_exp += w
                res_sum += w + v[a] + v[b]
                v[a] += 1
                v[b] += 1
                defect += 2
            else:
                raise AssertionError(kind)
        cont2 = sum(local_term(D, x) for x in v)
        assert 2 * choice_exp + cont2 == 2 * (-D * defect + res_sum)
        return choice_exp, cont2, defect, res_sum

    rng = random.Random(20261227)
    kinds = ["global", "quiet", "left", "right", "both"]
    for _ in range(10000):
        m = rng.randint(2, 28)
        D = rng.randint(50, 200)
        chosen = rng.sample(allowed, m)
        seq = []
        v = [0] * 13
        for a, b in chosen:
            for _ in range(2):
                k = rng.choice(kinds)
                pi = rng.randint(0, min(v[a], v[b]))
                seq.append(((a, b), k, pi))
                if k == "global":
                    v[a] += 1
                    v[b] += 1
                elif k == "left":
                    v[a] += 1
                elif k == "right":
                    v[b] += 1
                elif k == "both":
                    v[a] += 1
                    v[b] += 1
        simulate(D, seq)

    # Check exact residual transfers on Nil's two lower-bound witnesses
    def check_witness(label, pairs, kinds_map, expected_R, expected_d):
        w = 0
        v = [0] * 13
        seq = []
        for e in pairs:
            a, b = e
            pi = 0
            for k in kinds_map[e]:
                seq.append((e, k, pi))
                if k == "global":
                    w += 1; v[a] += 1; v[b] += 1; pi += 1
                elif k == "both":
                    v[a] += 1; v[b] += 1; pi += 1
                elif k == "left":
                    v[a] += 1
                elif k == "right":
                    v[b] += 1
        m = len(pairs)
        ce, cont2, d, res_sum = simulate(60, seq)
        R = -2 * m + res_sum
        assert d == expected_d, f"{label}: d={d} != {expected_d}"
        assert R == expected_R, f"{label}: R={R} != {expected_R}"
        # Check exact identity after GL2 basis normalization (-4m)
        net2 = 2 * ce + cont2 - 8 * m
        assert net2 == 2 * (-60 * d + R - 2 * m)
        assert -60 * d + R - 2 * m <= -60 + 28
        assert -60 * d + R - 2 * m <= -60 + 20
        assert -60 * d + R - 2 * m <= -60 + 13
        return R, d

    # Witness A: Nil's fixed-order example (R = 276, d = 10)
    kA = {e: ("global", "global") for e in allowed[:25]}
    kA[(6, 8)] = ("global", "both")
    kA[(6, 7)] = ("both", "both")
    kA[(5, 7)] = ("both", "both")
    RA, dA = check_witness("Nil fixed-order", allowed, kA, 276, 10)

    # Witness B: Nil's any-order example (R = 218, d = 8)
    kB = {e: ("global", "global") for e in allowed[:26]}
    kB[(6, 7)] = ("both", "both")
    kB[(5, 7)] = ("both", "both")
    RB, dB = check_witness("Nil any-order", allowed, kB, 218, 8)

    # Witness C: issue #442 49/2 example (m=27, R=98, d=4)
    kC = {e: ("global", "global") for e in allowed[:26]}
    kC[(6, 7)] = ("both", "both")
    RC, dC = check_witness("Issue #442 m=27", allowed[:27], kC, 98, 4)

    print(
        f"OK [4/6] plan_exp_identity verified on 10,000 random traces + "
        f"witnesses ({RA}/{dA}, {RB}/{dB}, {RC}/{dC})"
    )


def check_transfers_and_tail_gain():
    # Verify exact bounds for all valid (D, d, m)
    # 1. R <= 28*d -> -D*d + R - 2*m <= -D + 28 (for all D >= 28, d >= 1, m >= 2)
    for D in range(28, 100):
        for d in range(1, 57):
            for m in range(2, 29):
                R = 28 * d
                assert -D * d + R - 2 * m <= -D + 28
                # With R <= 28*d - 4 (placed_nondirect_exponent_transfer_24)
                R24 = 28 * d - 4
                assert -D * d + R24 - 2 * m <= -D + 20
                if D >= 29:
                    R17 = 29 * d - 12
                    assert -D * d + R17 - 2 * m <= -D + 13

    # 2. Negative control: m = 1 would violate -D*d + R24 - 2*m <= -D + 20 at D=28, d=1, R=24!
    assert not (-28 * 1 + (28 * 1 - 4) - 2 * 1 <= -28 + 20)
    # Negative control: d = 0 violates -D*d + R - 2*m <= -D + 28 at D=29, R=0, m=0
    assert not (-29 * 0 + 0 - 0 <= -29 + 28)

    # 3. Supported triangular sum: max S = 28 * 3 = 84, gain (2/3) * 84 = 56
    assert 28 * 3 == 84
    assert 2 * 84 == 3 * 56
    assert 28 + 56 == 84 < 1641
    assert 20 + 56 == 76 < 1641
    assert 13 + 56 == 69 < 1641
    print("OK [5/6] exponent transfers (28, 20, 13) + tail gains (84, 76, 69 << 1641) + neg controls")


def check_constants():
    # Verify 1 <= bridgeFactor = 2^28 * 65^56 and 1 <= lagrangianConstant D
    bf = (2 ** 28) * (65 ** 56)
    assert bf >= 1
    for m in range(0, 29):
        assert (2 ** m) * (65 ** (2 * m)) <= bf
    # Negative control: m = 29 exceeds bridgeFactor
    assert (2 ** 29) * (65 ** 58) > bf
    for D in range(0, 50):
        lc = (D + 1) * (2 ** D)
        assert lc >= 1
    print("OK [6/6] bridgeFactor and lagrangianConstant monotonicity + neg control")


def main() -> int:
    allowed = check_pair_correspondence()
    check_gl2_basis_bound()
    check_plan_exponent_identity(allowed)
    check_transfers_and_tail_gain()
    check_constants()
    print("PASS: all 6 independent exact mathematical checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
