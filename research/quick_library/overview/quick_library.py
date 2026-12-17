"""Replay a stored-pair truth table feeding a stationary 54-tick mixer.

Site 21 holds a, site 23 holds b and site 69 begins an arbitrary suffix.
The table is indexed by 2*a+b. The only detector is 00001 at sites 1..5.
"""
from research import REPO_ROOT
import argparse
from functools import lru_cache
from itertools import product
from pathlib import Path

from research.general.orbits import orbits
from research.quick.jump.quick_jump import TABLE
from research.quick.lifetime.quick_lifetime_boxes import pack
from research.quick.mixer.quick_mixer import PAIRS, period_bits
from research.quick.sample.quick_sample import KEYS
from research.general.rule30.rule30 import Row, binary

# (duration, site-zero requests, site-one requests, four truth table entries)
BRIDGES = (
    (25, 0x174d000, 0x20fff, 0),
    (27, 0x5ff5b85, 0x2078, 1),
    (41, 0x17fd6b469f3, 0x843840c, 3),
    (61, 0x17fd6ffadfabfe80, 0x80010040007f, 8),
    (50, 0x2ffadff489b60, 0x100004609f, 10),
    (43, 0x5ff5bfeb60c, 0x200041f3, 6),
    (43, 0x5ff5bffd960, 0x2000049f, 7),
    (34, 0x2ffadf9b6, 0x100441, 3),
    (33, 0x17eccb534, 0x1304083, 13),
    (26, 0x2e9a000, 0x41fff, 0),
)
HOLD = (4, 7, 0)
INVERT = (15, 0x5ff5, 2)
PAD = (45, 0x17fd6fd827f5, 0x80279002)
# Bridge index, extra holds, use padding, final inversions.
BOARD = (
    (0, 12, 0, 2), (1, 4, 0, 4), (1, 19, 0, 0), (2, 8, 0, 2),
    (3, 3, 0, 2), (4, 2, 0, 3), (5, 0, 0, 4), (6, 0, 0, 4),
    (6, 0, 1, 1), (5, 0, 1, 1), (4, 2, 1, 0), (6, 15, 0, 0),
    (7, 6, 0, 3), (8, 10, 0, 2), (1, 4, 1, 1), (9, 8, 0, 3),
)
# The two short banks. Prepending 0x5f on seven sites makes the deep banks.
SHALLOW = (
    (0x055df, 0x1d5df, 0x3d5df, 0x5d5df, 0x855df, 0x9d5df, 0xbd5df,
     0xc55df, 0xdd5df, 0xfd5df),
    (0x05f5f, 0x0df5f, 0x15f5f, 0x35f5f, 0x55f5f, 0x6df5f, 0x7df5f,
     0x85f5f, 0x8df5f, 0x95f5f, 0xb5f5f, 0xbdf5f, 0xcdf5f, 0xd5f5f,
     0xedf5f, 0xf5f5f, 0xfdf5f),
)
WATCH = ("sample", "emit")


def commands(ticks, c, q):
    return [2*((c >> i) & 1) + ((q >> i) & 1) for i in range(ticks)]


def program(wait, gate):
    """The left rail does not depend on either input or the suffix."""
    if wait < 0 or not 0 <= gate < 16:
        raise ValueError("expected nonnegative wait and gate in 0..15")
    j, holds, padding, inv = BOARD[(gate >> 2) + 4*(gate & 3)]
    op = ((commands(*HOLD) * holds) + commands(*BRIDGES[j][:3]) +
          commands(*PAD) * padding + commands(*INVERT) * inv)
    assert len(op) == 103
    return [0, 2, 2, 2]*10 + [0] + commands(*HOLD)*(2*wait) + op


def packet(wait, gate, ops, a, b, suffix=""):
    """Encode a finite program, data bits and optional suffix for the codebook."""
    program(wait, gate)
    data(a, b, suffix)
    a, b = int(a), int(b)
    codes = {"sample": "00", "emit": "01", "clear": "10"}
    try:
        tail = "".join(codes[op] for op in ops)
    except KeyError as exc:
        raise ValueError("unknown operation") from exc
    return "1"*wait + "0" + f"{gate:04b}"[::-1] + tail + "11" + f"{a}{b}" + suffix


def compile_packet(word):
    """Compile a well-formed codebook packet into a fixed-tail Rule 30 row."""
    word = binary(word)
    wait = word.find("0")
    if wait < 0 or len(word) < wait+9:
        raise ValueError("incomplete instruction header")
    gate = int(word[wait+1:wait+5][::-1], 2)
    pos = wait+5
    ops = []
    while pos+4 <= len(word):
        pair = word[pos:pos+2]
        pos += 2
        if pair == "11":
            return seed(wait, gate, int(word[pos]), int(word[pos+1]), word[pos+2:], ops)
        ops.append(("sample", "emit", "clear")[int(pair, 2)])
    raise ValueError("missing command terminator or data bits")


def left_bits(seq, tail):
    """Invert the requested columns, reading from site 0 towards the left."""
    bits = list(tail)
    padded = bits + [0]*(-len(bits) % 8)
    buf = bytearray(sum(padded[j+i] << i for i in range(8))
                    for j in range(0, len(padded), 8))
    for pair in reversed(seq):
        for i, v in enumerate(buf):
            pair, buf[i] = TABLE[pair][v]
    return "".join(f"{v:08b}"[::-1] for v in buf)[:len(bits)]


def margin(wait, length):
    groups, residue = divmod(144+8*wait+54*(length+1), 24)
    return 16 + 429*groups + 286*residue


@lru_cache(maxsize=32)
def finite_left(wait, gate, ops):
    """A complete finite patch and one copy of the common left period."""
    seq = program(wait, gate)
    for op in (*ops, "clear"):
        seq.extend(commands(54, *PAIRS[op]))
    k = margin(wait, len(ops))
    tail = list(period_bits(11775, 4096, 15, 11, k+2145))
    west = left_bits(seq, tail)
    assert west[k:] == "".join(map(str, tail[16:16+2145]))
    return west[:k][::-1], west[k:]


@lru_cache(maxsize=32)
def periodic_left(wait, gate, ops, width):
    """Just the cone needed to replay the indefinitely repeating driver."""
    if not ops or width <= 0:
        raise ValueError("need a nonempty cycle and positive rail width")
    c, q = (sum(PAIRS[op][i] << (54*j) for j, op in enumerate(ops)) for i in (0, 1))
    rail = period_bits(c, q, 54*len(ops), 0, width)
    return left_bits(program(wait, gate), rail)[::-1]


def data(a, b, suffix=""):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    x = 0x1060932 | (a << 20) | (b << 22)
    return f"{x:068b}"[::-1] + binary(suffix) + "1"


def seed(wait, gate, a, b, suffix="", ops=("emit",)):
    prior, wall = finite_left(wait, gate, tuple(ops))
    return Row(prior + data(a, b, suffix), 1-len(prior), wall, "0")


def replay(wait, gate, a, b, suffix="", ops=("emit",), *, cycles=None,
           extra=64, backend="auto"):
    """Run Rule 30 once, comparing the physical cells with the protocol."""
    if extra < 0 or (cycles is not None and cycles < 1):
        raise ValueError("need a positive repeat count and nonnegative extension")
    ops = tuple(ops)
    if any(op not in PAIRS for op in ops):
        raise ValueError("unknown operation")
    start = 144+8*wait
    if cycles is None:
        word = ops
        end = start+54*len(word)+extra
        row = seed(wait, gate, a, b, suffix, ops)
    else:
        word = ops*cycles
        end = start+54*len(word)
        west = periodic_left(wait, gate, ops, end+1)
        row = Row(west + data(a, b, suffix), -end)
    assert (row[21], row[23]) == (a, b)
    name, obs = orbits.sample(row, [(t, 1, 17) for t in range(end+1)], backend)
    hits = [t for t, s in enumerate(obs) if s.startswith("00001")]
    for k in range(wait+1):
        s = obs[41+8*k]
        assert int(s[13]) == 1-a and int(s[9 if a else 16]) == b
    answer = gate >> (2*a+b) & 1
    state = answer
    samples, pulses = [], []
    for i, op in enumerate(word):
        t = start+54*i
        assert int(obs[t][6]) == int(obs[t][8]) == state
        if op == "sample":
            fresh = int(obs[t+19][9])
            samples.append(fresh)
            state = 1-(state | fresh)
        elif op == "emit":
            if not state:
                pulses.append(t+17)
            state ^= 1
        else:
            state = 0
    t = start+54*len(word)
    assert int(obs[t][6]) == int(obs[t][8]) == state
    assert hits == pulses
    if ops == WATCH and cycles:
        first = 0 if answer else next((i for i, v in enumerate(samples) if v), cycles)
        assert hits == [start+71+108*i for i in range(first, cycles)]
    return name, answer, samples, hits


def _certificate(key, seq, groups):
    """Independently reconstruct every packed route in one Lean certificate."""
    text = (REPO_ROOT / "Rule30" / f"QuickLibrary{key}.lean").read_text()
    steps, c, q = seq
    assert f"pulse {hex(c)} {hex(q)}" in text
    assert f"Wire.of {steps} " in text
    for tag, width, states, target in groups:
        def record(t):
            words = pack(width, sorted(states))
            assert f"| {tag}, {t} => ⟨{width},{len(states)},{words}⟩" in text

        record(0)
        for t in range(steps):
            u, v = (c >> t) & 1, (q >> t) & 1
            assert all((u or (x & 1) == v) and x % 32 != 16 for x in states)
            dest_width = width if key == "Hold" else max(16, width-1)
            edges = []
            for x, bit in product(sorted(states), range(2)):
                z = x | (bit << width)
                y = (2*z+u) ^ (z | (z >> 1))
                edges.append(y % (1 << dest_width))
            states = set(edges)
            width = dest_width
            if t+1 == steps:
                assert states <= set(target)
                states = target
            labels = {x: i for i, x in enumerate(sorted(states))}
            assert len(labels) <= 128
            links = pack(7, (labels[x] for x in edges))
            assert f"| {tag}, {t} => {links}\n" in text
            record(t+1)


def validate():
    label = ("false", "true")
    roots = SHALLOW + tuple(tuple(0x5f + (x << 7) for x in bank) for bank in SHALLOW)
    for key, seq, change in (("Pad", PAD, 0), ("Invert", INVERT, 1)):
        _certificate(key, seq, [(label[v], 16, KEYS[v], KEYS[v ^ change]) for v in (0, 1)])
    source = [(f"{label[j//2]}, {label[j%2]}", 20+7*(j//2), root)
              for j, root in enumerate(roots)]
    _certificate("Hold", HOLD, [(*src, roots[j ^ 1]) for j, src in enumerate(source)])
    for i, (ticks, c, q, table) in enumerate(BRIDGES):
        _certificate(f"Bridge{i}", (ticks, c, q),
                     [(*src, KEYS[table >> j & 1]) for j, src in enumerate(source)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wait", type=int, default=3)
    parser.add_argument("--cycles", type=int, default=8)
    parser.add_argument("--suffix", default="1011")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    validate()
    print("All 13 sets of finite routes agree with the Lean tables.")
    count = 0
    for gate, a, b in product(range(16), range(2), range(2)):
        for ops, cycles in ((("emit",), None), (WATCH, args.cycles)):
            name, _, _, _ = replay(args.wait, gate, a, b, args.suffix, ops,
                                   cycles=cycles, backend=args.backend)
            count += 1
    print(f"{count} ordinary runs passed using {name}, including {args.cycles} alarm cycles.")


if __name__ == "__main__":
    main()
