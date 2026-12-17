"""Arbitrary-tail single-bit decision on the repaired Climb interface."""
from argparse import ArgumentParser

from research.canal.climb.canal_climb import cycle, medium
from research.coupler.causal.coupler_projection import advance, column
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import SAFE, PACKET, WALL
from research.watch_head_canal.parity.watch_head_canal_parity import fit_trace
from research.general.rule30.rule30 import Row

PHASE, WIDTH, HEADER = next(cycle())[0]
PIN = 124
MERGE = 16
CODES = (0x2170, 0x2770)


def word(control, pin):
    """The only specified eastern cells are sites 94 through 124."""
    return HEADER | CODES[control] << WIDTH | pin << (PIN-1)


def compress(width, words):
    """Project to six uncertain bits above the longest common prefix."""
    base = min(words)
    changes = 0
    for v in words:
        changes |= v ^ base
    if changes:
        width = min(width, (changes & -changes).bit_length()-1+6)
    return width, {v % (1 << width) for v in words}


def successor(t, state):
    width, words = state
    if not column(0, t) and any(v & 1 for v in words):
        raise AssertionError("early contact")
    return compress(width, advance(words, t, width))


def paths(send):
    """Both controls share a certificate from the sixteenth step onward."""
    heads = []
    for control in range(2):
        pin = control if send else 1-control
        head = [(PIN, {word(control, pin)})]
        for t in range(MERGE-1):
            head.append(successor(t, head[-1]))
        heads.append(head)
    a, b = (successor(MERGE-1, head[-1]) for head in heads)
    width = min(a[0], b[0])
    tail = [compress(width, a[1] | b[1])]
    end = 310 if send else 357
    for t in range(MERGE, end):
        tail.append(successor(t, tail[-1]))
    width, words = tail[-1]
    if send:
        if column(0, end) or width < 16 or any(v % 65536 != PACKET for v in words):
            raise AssertionError("missing packet")
    else:
        allowed = SAFE
        for t in range(end % 13):
            allowed = advance(allowed, t, 11)
        if width < 11 or any(v % 2048 not in allowed for v in words):
            raise AssertionError("missing lock")
    return heads, tail


def stage(state):
    width, words = state
    fixed = width-6
    base = min(words) % (1 << fixed)
    assert all(v % (1 << fixed) == base for v in words)
    free = ",".join(str(v >> fixed) for v in sorted(words))
    return f"⟨{fixed},0x{base:x},[{free}]⟩"


def emit(send):
    heads, tail = paths(send)
    name = "positive" if send else "negative"
    print(f"def {name}Tail : List Stage :=\n  [" + ",\n   ".join(map(stage, tail)) + "]\n")
    for i, head in enumerate(heads):
        print(f"def {name}{i} : Stage := " + stage(head[0]))
        print(f"def {name}{i}Path : List Stage :=\n  [" +
              ",\n   ".join(map(stage, head[1:])) + f"] ++ {name}Tail\n")


def prepared(n, control, east):
    """Place a finite eastern source and fit the western repair strip."""
    if n < 0 or east < 0 or control not in (0, 1):
        raise ValueError("expected nonnegative count, binary control and finite source")
    width = 107*n + 123
    z, boundaries = east, []
    for _ in range(16*n):
        boundaries.append(z & 3)
        z ^= z >> 1 | z >> 2
    target = medium(123*n, 16*n) >> (16*n) | word(control, 0) << (107*n)
    patch = fit_trace(boundaries, target, width)
    return Row(f"{patch | east << width:0{width}b}"[::-1], 1, WALL)


def replay(n, control, east, backend="auto"):
    """Read the pin only for validation. Alarm windows are tested every tick."""
    row = prepared(n, control, east)
    date = 403*n+310
    queries = [(16*n, 123*n+124, 1)]
    queries += [(t, -7, 9) for t in range(date+101)]
    queries += [(date, 1, 16)]
    mode, result = sample(row, sorted(queries), backend)
    table = dict(zip(sorted(queries), result))
    words = [table[q] for q in queries]
    match = int(words[0]) == control
    windows = words[1:-1]
    at = next((i for i, w in enumerate(windows) if w[-2:] == "01"), None)
    zero = "".join(w[7] for w in windows).find("000")
    west = "".join(w[0] for w in windows).find("00")
    if match:
        if (at, zero, west) != (date, date-1, date+13) or int(words[-1][::-1], 2) != PACKET:
            raise AssertionError("unexpected packet or alarm")
    elif (at, zero, west) != (None, -1, -1):
        raise AssertionError("spurious alarm")
    return mode, int(words[0]), at


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", choices=("send", "lock"))
    args = parser.parse_args()
    if args.table:
        emit(args.table == "send")
    else:
        for positive in (True, False):
            fronts, merged = paths(positive)
            print("send" if positive else "lock", len(merged)+MERGE-1, "ticks")
