"""A 17-cell opening word and a decisive moving Queue bit.

The ordinary orbit is never edited. A diagnostic makes one change
after sampling the promotion tick. Finite observation compares the
two runs. The Lean proofs supply the permanent silence statements.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT, inverse
from research.compass_queue.flare_relay.compass_queue_flare_relay import PHASES, tape, wire
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", "", "01"))
HEADER = int(("1"+"".join(PROGRAM.rules)+"1")[::-1], 2)
KEY = 0x2D1
PROFILES = (
    (37, 721, 0), (37, 9937, 0), (37, 47825, 0), (37, 67281, 0),
    (44, 16302, 21), (44, 57262, 21), (81, 31826, -11),
    (89, 40194, 13), (89, 77058, 13), (89, 105730, 13),
    (130, 5345, -7), (130, 31073, -7), (130, 47457, -7),
)
PROFILE = {word: (p, c) for p, word, c in PROFILES}


def upper(word):
    return evolve(HEADER << 7, 2*(launch(0, word) % 32)+1)


def layout(word):
    t = max(0, len(word)-1)
    wait, n = (6, 14+8*t) if t else (98, 68)
    return t, wait, n, 12+13*n


def destination(word):
    t, wait, _, a = layout(word)
    raw = upper(wire(word) if t else word)
    wall = "".join(bit(37+i-a) for i in range(9, a))
    return wall+f"{KEY:017b}"[::-1]+f"{evolve(raw, wait):012b}"[::-1]


def encode(word):
    """Total map with a correctness theorem on two specified families."""
    binary(word)
    t, wait, _, a = layout(word)
    raw = upper(wire(word) if t else word)
    wall = "".join(bit(37+i-a) for i in range(9, a))
    bits = wall+f"{KEY:017b}"[::-1]
    # Key.prepare uses a blank continuation. The solver only needs
    # the two upper boundary cells from strictly earlier ticks.
    for u in reversed(range(wait)):
        y = evolve(raw, u)
        tail = [(y >> 1) & 1, y & 1]
        for z in reversed(bits[1:]):
            tail.append(int(z) ^ (tail[-1] | tail[-2]))
        bits = "".join(map(str, reversed(tail[2:])))
    bits += f"{raw:012b}"[::-1]
    for _ in range(t):
        bits = inverse(bits)
    return Row(bits+"0", 9, LEFT)


def boundary(bits):
    """Decode the number of remaining ticks without knowing the time."""
    wall = bits[:143]
    p = PHASES[wall]
    a = next(i for i, v in enumerate(bits) if v != wall[i % 143])
    r = bits.rfind("1")
    value = int(bits[a:a+17][::-1], 2)
    phase, correction = PROFILE[value]
    k, rem = divmod(3*(r-a)-84+correction, 23)
    if rem or (p+a) % 143 != phase or (value in (721, 9937)) != (k == 0):
        raise AssertionError(("profile", a, value, k, p))
    return k, r, value


def read_prefix(bits):
    k, r, _ = boundary(bits)
    t, rem = divmod(r+9-143+k-222, 104)
    if rem or t < 3 or t % 3 or not 6 <= k <= t+6:
        raise ValueError("outside the long prepared prefix")
    top = int(bits[r-15:r+1][::-1], 2)
    return t//3-1, (evolve(top, k-6) >> 7) & 1, t+6-k


@dataclass(frozen=True)
class Record:
    backend: str
    prefix: int
    pair_writes: int
    first_mark_step: int | None
    opening: int
    tap: int
    before_change: int
    socket: int
    first_alarm: int | None
    diagnostic: bool


def replay(word, diagnostic=False, backend="auto"):
    row = encode(word)
    t, wait, n, a = layout(word)
    m = t//3-1
    if t and (m < 0 or word != tape(m, int(word[0]))):
        raise ValueError("expected length at most one or a Relay input")
    opening = t+wait
    hit = opening+3+26*(n+2)
    horizon = hit+11
    windows = [(u, -2, 4) for u in range(horizon+1)]
    width = 143+a+17+12-9
    windows.extend((u, 9-143, width) for u in range(opening+1))
    windows.append((opening+3, a+7, 8))
    windows.sort()
    edit = (opening, a+17) if diagnostic else None
    mode, raw = sample(row, windows, backend, flip=edit)
    values = dict(zip(windows, raw, strict=True))
    states = list(PROGRAM.states(word, t+6))
    mark = next((i for i, (p, w) in enumerate(states) if p == 1 and w.startswith("1")), None)
    writes = sum(p == 2 and w.startswith("1") for p, w in states[:t])
    if (t and writes != m+1) or (t and states[t][1][:3] != wire(word)):
        raise AssertionError("missing prior writes")
    if t and mark is None and (not states[t][1] or states[t] != states[t+3]):
        raise AssertionError("missing cycle")
    if mark is not None:
        if mark != t+1 or launch(3, states[mark][1]) != launch(0, states[t][1])+wait//2:
            raise AssertionError("incorrect Queue timing")
    top = upper(states[t][1])
    if (evolve(top, 1) >> 7 != HEADER or evolve(top, 32) ^ top != 1
            or launch(0, states[t][1]) % 32 != launch(0, states[t][1][:2]) % 32):
        raise AssertionError("fixed header or tap four failed")
    for u in range(opening+1):
        bits = values[u, 9-143, width]
        k, r, label = boundary(bits)
        if k != opening-u or label == 9937:
            raise AssertionError(("spurious opening", u, label, k))
        if t and u <= t and read_prefix(bits) != (m, int(word[0]), u):
            raise AssertionError(("prefix", u))
        if u >= t:
            observed = int(bits[r-11:r+1][::-1], 2)
            if observed != evolve(top, u-t):
                raise AssertionError(("retained ray", u))
    end = values[opening, 9-143, width][143:]
    if end != destination(word):
        raise AssertionError("wrong opening row")
    before = int(end[a+17-9])
    socket = int(values[opening+3, a+7, 8][::-1], 2)
    if socket != 48+128*(before ^ diagnostic):
        raise AssertionError(("socket", socket, before))
    first = next((u for u in range(horizon+1) if values[u, -2, 4] == "0011"), None)
    expected = hit if ((mark is not None) ^ diagnostic) else None
    if before != int(mark is None) or first != expected:
        raise AssertionError(("response", word, before, first, expected))
    return Record(mode, t, writes, mark, opening, a+17, before, socket, first, diagnostic)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in ("", "0", "1", tape(args.count, 0), tape(args.count, 1)):
        print(repr(word), replay(word, backend=args.backend))
        if args.diagnostic:
            print("single change", replay(word, True, args.backend))
