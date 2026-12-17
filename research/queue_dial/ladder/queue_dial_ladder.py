"""Full-generation CTS replay, two strobe scales and a depth-one terminal cone.

The common long preset, detector safety and the productive infinity
are Lean results. Only the 128-bit moving strip is evolved for 2**20 ticks.
"""
from functools import lru_cache

from research.copper.flag.copper_flag import ANCHOR, STAMP, placement
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Program, Row

PROGRAM = Program(("10", "0"))


def source(n, b):
    """Return the initial tape, 00/10 command and elapsed strobes."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative index and one bit")
    chunks = ["0"]
    for _ in range(n+1):
        chunks.append(chunks[-1] + "10" + chunks[-1])
    seeds = [u*(1+b) + "10" for u in chunks]
    pad = 0 if b else sum(map(len, chunks[1:]))
    word = "0"*pad + seeds[-1]
    if int(word[1]) != b or word.count("1")+b != 1 << (n+1+b):
        raise AssertionError("input code")
    k = pad + sum(map(len, seeds[1:])) + 2
    states = list(PROGRAM.states(word, k+6))
    i = pad
    for w in reversed(seeds):
        if states[i] != (0, w):
            raise AssertionError("missing full generation")
        i += len(w)
    end = ["10", "010"]*3 + ["10"] if b else ["00", "0", ""]
    if [s for _, s in states[k:]] != end or any(t == "00" for _, t in states[:k]):
        raise AssertionError("wrong stop or live branch")
    elapsed = 0
    for i, (p, w) in enumerate(states[:k]):
        emit = PROGRAM.rules[p] if w[0] == "1" else ""
        out = sum((1+int(c)) << j for j, c in enumerate(emit))
        elapsed += ((1 if emit else 3) << i) + (out << (i+1+len(w)))
    if elapsed % 2 != 1 or elapsed != age(k, end[0])-age(0, word):
        raise AssertionError("bad launch interval")
    return word, k, elapsed


def timing(n):
    _, k, e = source(n, 0)
    _, j, f = source(n, 1)
    modulus = 1 << (k+701)
    p = (-pow(e*f, -1, modulus)) % modulus
    strides = (128*p*f, 128*p*e)
    ticks = 128 + strides[0]*e
    if j != k or ticks != 128 + strides[1]*f or ticks % (128*modulus):
        raise AssertionError("misaligned return")
    return strides, ticks


@lru_cache(maxsize=1)
def anchor_tap():
    """Find the depth-one changed site in a moving suffix."""
    x = sum(ANCHOR[i] << (i+99) for i in range(-99, 29))
    z = x
    for _ in range(128 << (source(0, 0)[1]+1)):
        z ^= (z >> 1) | (z >> 2)
    if x == z:
        raise AssertionError("strip too short")
    return (x ^ z).bit_length()-100


def replay(b, backend="auto", *, flip=False):
    """Replay the two depth-one plates and optional separate veto copies."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    offset, lag = placement(anchor_tap())
    roof = 29-offset+lag
    _, (tail,) = sample(ANCHOR, [(lag, 32+offset, roof-31)], backend)
    row = Row(f"{STOCK | b << 30:031b}"[::-1] + tail, 1, wall(PHASE), "0")
    if row[31] != b or "".join(str(row[roof-1+i]) for i in range(3)) != "100":
        raise AssertionError("contact or header")
    mode, rows = sample(row, [(t, -510, 542) for t in range(388)], backend,
                        flip=(0, 31) if flip else None)
    first = next((i for i, bits in enumerate(rows) if bits.startswith(STAMP)), None)
    if first != (None if b ^ flip else 72):
        raise AssertionError("bad detector")
    if b ^ flip and int(rows[42][511:522][::-1], 2) not in LOCKS[(PHASE+42) % 13]:
        raise AssertionError("missing quiet lock")
    return mode, first


if __name__ == "__main__":
    for n in range(6):
        print(n, [source(n, b)[1] for b in (0, 1)], timing(n)[1].bit_length())
    print("tap", anchor_tap())
    for d in (0, 1):
        print(d, replay(d), replay(d, flip=True))
