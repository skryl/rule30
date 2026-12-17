"""Classify three consecutive unguarded Rule 30 inputs at a western detector."""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, WEST_TAIL
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import A, B, LOCKED

PROGRAMS = {
    (0, 0x00): (33, 0xaa9c7f2a),
    (0, 0x01): (62, 0x97e93072a9c7f2a),
    (0, 0x10): (45, 0x9172a9c7f2a),
    (0, 0x11): (45, 0x5cf2a9c7f2a),
    (0, 0x44): (46, 0x9172a9c7f2a),
    (0, 0x45): (50, 0xf3852a9c7f2a),
    (0, 0x54): (48, 0x5d212a9c7f2a),
    (0, 0x55): (44, 0x6972a9c7f2a),
    (0, 0xaa): (46, 0x4f8ea9c7f2a),
    (0, 0xab): (44, 0x1972a9c7f2a),
    (0, 0xba): (51, 0x1d2a52a9c7f2a),
    (0, 0xbb): (48, 0x5810ea9c7f2a),
    (0, 0xee): (49, 0xecf9ea9c7f2a),
    (0, 0xef): (51, 0x29d072a9c7f2a),
    (0, 0xfe): (68, 0xcd5f79322a9c7f2a),
    (0, 0xff): (36, 0x4ea9c7f2a),
    (1, 0x00): (33, 0x1aa9c7f2a),
    (1, 0x01): (52, 0xfc3f1ea9c7f2a),
    (1, 0x10): (51, 0x7567b2a9c7f2a),
    (1, 0x11): (45, 0x18772a9c7f2a),
    (1, 0x46): (45, 0x1f172a9c7f2a),
    (1, 0x47): (50, 0x23a9aea9c7f2a),
    (1, 0x56): (48, 0xecf9ea9c7f2a),
    (1, 0x57): (48, 0x83212a9c7f2a),
    (1, 0xa8): (44, 0xe972a9c7f2a),
    (1, 0xa9): (51, 0x764652a9c7f2a),
    (1, 0xb8): (51, 0x47f132a9c7f2a),
    (1, 0xb9): (52, 0xc98252a9c7f2a),
    (1, 0xee): (45, 0x1e972a9c7f2a),
    (1, 0xef): (54, 0x3fabdaea9c7f2a),
    (1, 0xfe): (58, 0x3e27b28ea9c7f2a),
    (1, 0xff): (36, 0xcea9c7f2a),
}


def allowed(prior, mask):
    """Return whether this truth function survives the two merging arguments."""
    if prior not in (0, 1) or not 0 <= mask < 256:
        raise ValueError("expected one preceding bit and an eight-bit truth mask")
    pairs = ((2, 6), (3, 7), (3, 5), (1, 2 if prior else 3))
    return all((mask >> a ^ mask >> b) & 1 == 0 for a, b in pairs)


def _evolve(x):
    for _ in range(11):
        x ^= (x >> 1) | (x >> 2)
    return x


@lru_cache(maxsize=None)
def _keep(edge):
    """How many of twelve uncertain cells agree in every continuation?"""
    retained = 12
    base = _evolve(edge)
    for ext in range(1, 4096):
        if ext >= 1 << retained:
            break
        delta = base ^ _evolve(edge | ext << 22)
        if delta:
            retained = min(retained, (delta & -delta).bit_length()-1)
    return retained


def widths(n, w, code, answer):
    """Produce the list of checked widths for one initial triple."""
    w |= code << n
    n += 3
    out = []
    while True:
        if n >= 35 and w % (1 << 35) == B | 4 << 32:
            assert answer
            return out
        if n >= 32 and w % (1 << 32) == LOCKED:
            assert not answer
            return out
        assert n >= 32 and w % (1 << 32) in (A, B) and len(out) < 32
        n = n-12+_keep(w >> (n-22))
        w = (_evolve(w << 22 | 0xc2ce6) >> 12) % (1 << n)
        out.append(n)


def certificate():
    """Regenerate the lookup definition in WatchHeadCanalSoloTripleData."""
    text = ["def lookup : Bool → Nat → Circuit"]
    for (p, m), (n, w) in PROGRAMS.items():
        assert w >> (n-1) == p and allowed(p, m)
        rows = [widths(n, w, i, m >> i & 1) for i in range(8)]
        traces = str(rows).replace(" ", "")
        text.append(f"  | {str(bool(p)).lower()}, 0x{m:02x} => ⟨{n},0x{w:x},")
        text.append(f"    {traces}⟩")
    text.append("  | _, _ => ⟨0,0,[]⟩")
    return "\n".join(text)



def expand(f):
    """Truth mask on (x, x XOR (y OR z)) in 00, 01, 10, 11 order."""
    if not 0 <= f < 16:
        raise ValueError("expected a four-bit pair mask")
    result = 0
    for code in range(8):
        a = code & 1
        b = a ^ int(code >= 2)
        result |= (f >> (2*a+b) & 1) << code
    return result


def replay(prior, mask, code, site=205, suffix="", backend="auto"):
    """One exact Rule 30 light cone. Return backend, moving pair, first break."""
    if not allowed(prior, mask) or not 0 <= code < 8 or site < 205:
        raise ValueError("use an allowed mask, a triple value in 0..7 and site ≥205")
    n, seed = PROGRAMS[prior, mask]
    row = Row(bits(seed, n)+bits(code, 3)+binary(suffix), site-n, WEST_TAIL)
    stop = 270+65*((site+30)//19+2)
    tests = [(0, site, 3), (0, 0, 1), (1, site+1, 2)]
    tests.extend((t, 0, 1) for t in range(1, stop+1))
    engine, raw = sample(row, tests, backend)
    assert raw[0] == bits(code, 3)
    pair = raw[0][0]+raw[2][0]
    trace = raw[1]+"".join(raw[3:])
    alarm = next((i for i in range(137, len(trace)) if trace[i] != trace[i-137]), None)
    assert bool(mask >> code & 1) == (alarm is not None)
    return engine, pair, alarm


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", action="store_true")
    parser.add_argument("--prior", type=int, default=0)
    parser.add_argument("--mask", type=lambda s: int(s, 0), default=0x54)
    parser.add_argument("--site", type=int, default=205)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    args = parser.parse_args()
    if args.certificate:
        print(certificate())
    else:
        print("backend triple pair first_break")
        for i in range(8):
            name, pair, tick = replay(args.prior, args.mask, i, args.site,
                                      args.suffix, args.backend)
            print(name, bits(i, 3), pair, tick if tick is not None else "-")
