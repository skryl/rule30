"""A fixed four-cell alarm after an unbounded number of Queue writes.

Each replay checks a finite ordinary cone. The optional diagnostic
restarts with a single change after sampling the promotion tick.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT, inverse
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", "1", "01"))
HEADER = int(("1"+"".join(PROGRAM.rules)+"1")[::-1], 2)
SPACER = 0x1DAB
PHASES = {"".join(bit(j+k) for k in range(143)): j for j in range(143)}


def tape(m, first):
    if m < 0 or first not in (0, 1):
        raise ValueError("expected nonnegative count and a bit")
    return f"{int(first)}01"+"101"*m+str(1-int(first))


def wire(word):
    word = binary(word)
    return word[-1:]+word[:1]+word[-1:]


def upper(word):
    return evolve(HEADER << 19, 4*(launch(0, word) % 512)+1)


def destination(word):
    t = max(0, len(word)-1)
    value = (upper(wire(word)) << 18) | (SPACER << 4) | 8
    wall = "".join(bit(47+i-104*t) for i in range(104*t))
    return wall+f"{value:043b}"[::-1]


def encode(word):
    """Total wiring map. Its correctness theorem has a restricted domain."""
    bits = destination(word)
    for _ in range(len(word)-1):
        bits = inverse(bits)
    return Row(bits+"0", 9, LEFT)


def read_prefix(bits):
    """Recover the input parameters and current command without a clock.

    The window starts at site 9-143 and includes the whole finite patch.
    """
    phase = PHASES[bits[:143]]
    wall = bits[:143]
    left = next(i for i, x in enumerate(bits) if x != wall[i % 143])
    right = bits.rfind("1")
    cycles, rem = divmod(right-left-36, 23)
    if rem not in (0, 3, 17):
        raise AssertionError(("boundary gap", right-left))
    remaining = 3*cycles + (0, 3, 17).index(rem)
    label = int(bits[left:left+6][::-1], 2)
    expected = (10, 41, 30)[remaining % 3] if remaining else 42
    if label != expected:
        raise AssertionError(("prefix trigger", label, remaining))
    total, offset = divmod(right+9-143-51+remaining, 104)
    if offset or total % 3 or remaining > total:
        raise AssertionError(("depth", total, remaining))
    elapsed = total-remaining
    if phase != (47+39*elapsed) % 143:
        raise AssertionError(("phase", phase, elapsed))
    top = int(bits[right-15:right+1][::-1], 2)
    return total//3-1, (evolve(top, remaining) >> 2) & 1, elapsed


@dataclass(frozen=True)
class Record:
    backend: str
    prefix: int
    pair_writes: int
    first_mark_step: int | None
    tap_transition: str
    first_low_pair: int | None
    first_alarm: int | None
    diagnostic: bool


def replay(word, diagnostic=False, backend="auto"):
    row = encode(word)
    t = max(0, len(word)-1)
    m = t//3-1
    if word and (m < 0 or word != tape(m, int(word[0]))):
        raise ValueError("expected empty or b01 (101)^m followed by the opposite bit")
    if diagnostic and not word.startswith("1"):
        raise ValueError("the diagnostic changes a generated mark")
    tap = (t+12, 48+104*t)
    horizon = (557 if diagnostic else 205)+209*t+11
    windows = [(u, -2, 4) for u in range(horizon+1)]
    for j in range(horizon//11):
        windows.extend(((11*j+10, 12, 1), (11*j+11, 12, 1)))
    width = 143+43+104*t
    windows.extend((u, 9-143, width) for u in range(t+1))
    windows.extend((t+z, 27+104*t+z, 25) for z in (0, 3, 4, 11, 12))
    windows.append((t+9, 19+104*t, 9))
    windows.sort()
    mode, raw = sample(row, windows, backend, flip=tap if diagnostic else None)
    values = dict(zip(windows, raw, strict=True))
    states = list(PROGRAM.states(word, t+6))
    mark = next((i for i, (p, w) in enumerate(states) if p == 1 and w.startswith("1")), None)
    writes = 0
    for u in range(t+1):
        bits = values[u, 9-143, width]
        if word and read_prefix(bits) != (m, int(word[0]), u):
            raise AssertionError(("prefix", u))
        if u < t and u % 3 == 2:
            phase, queue = states[u]
            if phase != 2 or not queue.startswith("1") or states[u+1][1] != queue[1:]+"01":
                raise AssertionError(("missed pair write", u))
            writes += 1
    if values[t, 9-143, width][143:] != destination(word):
        raise AssertionError("incorrect prepared destination")
    if states[t][1][:3] != wire(word):
        raise AssertionError("retained symbols disagree")
    y = upper(states[t][1])
    for z in (0, 3, 4, 11, 12):
        raw = int(values[t+z, 27+104*t+z, 25][::-1], 2)
        if raw != evolve(y, z):
            raise AssertionError(("high ray", z))
    if (evolve(y, 3) >> 19 != HEADER or (evolve(y, 1024) ^ y) != 1
            or (evolve(y >> 9, 64) ^ (y >> 9)) != 1):
        raise AssertionError("raw header or tap")
    edge = "".join(values[t+z, 27+104*t+z, 25][9] for z in (11, 12))
    if word and edge != "10":
        raise AssertionError(("tap transition", edge))
    if word.startswith("1"):
        if (mark != t+1 or states[mark] != (1, "101"*(m+1))
                or launch(3, states[mark][1]) != launch(0, states[t][1])+3):
            raise AssertionError("wrong promotion")
    else:
        if mark is not None or (word and states[t] != states[t+3]):
            raise AssertionError("wrong negative source")
        shield = int(values[t+9, 19+104*t, 9][::-1], 2)
        if shield != (419 if word else 3):
            raise AssertionError(("shield", shield))
    first = next((u for u in range(horizon+1) if values[u, -2, 4] == "0011"), None)
    low = next((j for j in range(horizon//11)
                if "0" in (values[11*j+10, 12, 1], values[11*j+11, 12, 1])), None)
    expected = (None, None)
    if mark is not None:
        expected = ((48 if diagnostic else 16)+19*t, (557 if diagnostic else 205)+209*t)
    if (low, first) != expected:
        raise AssertionError(("response", low, first, expected))
    return Record(mode, t, writes, mark, edge, low, first, diagnostic)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in ("", tape(args.count, 0), tape(args.count, 1)):
        print(repr(word), replay(word, backend=args.backend))
    if args.diagnostic:
        print("single change", replay(tape(args.count, 1), True, args.backend))
