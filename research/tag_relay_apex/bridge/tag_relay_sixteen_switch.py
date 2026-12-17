"""Exact fixed-geometry tables on moving Holly Four packets."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SLOT_TICKS, SLOT_SITE = 6329, -2640
TICKS, SITE = 16*SLOT_TICKS, 16*SLOT_SITE
PHASES = tuple(range(16))
SHIFTS = {
    "A": (5, 14, 4, 11, 3, 0, 8, 12, 9, 2, 13, 1, 6, 7, 10, 15),
    "F": (12, 13, 2, 8, 15, 7, 9, 3, 4, 5, 6, 10, 1, 0, 11, 12),
    "C": (4, 10, 0, 2, 15, 9, 13, 6, 11, 7, 12, 5, 14, 1, 3, 8),
    "D": (8, 0, 11, 12, 3, 7, 2, 10, 1, 6, 15, 4, 5, 14, 13, 9),
    "S": tuple(range(1, 16)) + (0,),
}
SPIN = (431285, 19, 13)
# Initial spins, nine-tick commands (width, value), final key.
_KEYS = {
    "A": (7, ((9, 353), (9, 212), (10, 455), (9, 283), (8, 168)), 296652),
    "F": (7, ((8, 226), (11, 1394), (8, 79), (8, 122), (10, 368)), 454375),
    "C": (8, ((8, 226), (11, 1393), (8, 94), (9, 6), (11, 1499), (8, 169),
              (11, 1498)), 387838),
    "D": (13, ((8, 231), (12, 1756), (8, 91), (10, 541), (9, 42), (8, 5),
               (10, 328), (9, 363)), 521160),
}
# Each token gives an opcode and the number of following spins.
# The initial number counts leading spins. The first field is the
# source phase acted on before any framing rotation.
_CARDS = (
    (0, "15 C7 A5 A2 C12 A2 C11 D3 C3 D9 D15 A7"),
    (0, "8 A5 A13 C2 C8 C4 A7 A11 C6 C0 C15 A0 A0"),
    (0, "12 C3 A3 A0 C14 A5 C14 C4 C5 C13 A2 A4 A0"),
    (0, "7 C5 C6 A5 A8 C1 A14 A12 C6 C3 C11 A1 A0"),
    (0, "3 C12 A4 A9 C6 C8 A0 C10 C0 A8 C13 A6 A0"),
    (0, "6 C10 A2 C7 C12 A7 A1 C13 A8 C2 C10 A1 A0"),
    (0, "13 C5 A4 A8 C7 A2 C13 C6 C12 C4 A3 A2 A0"),
    (0, "2 A2 A0 A9 C11 C9 C8 C10 C4 C10 A2 A12 A0"),
    (0, "5 A4 A7 C0 A8 C14 C6 C12 C2 A3 C15 A3 A0"),
    (14, "13 A2 A7 C15 A4 C6 C5 C4 C8 A4 C8 F3 A0"),
    (10, "3 C13 A1 C0 A3 A8 C14 F3 C8 C7 A10 A9 C0"),
    (12, "2 A8 A4 C6 C7 A7 C7 F10 A7 C12 C7 C2 A0"),
    (9, "13 C11 A9 A3 A2 C14 C0 C4 F12 C5 A2 C4 A0"),
    (15, "12 A7 A0 C5 C7 C7 A13 C0 F12 C8 A6 A2 C0"),
    (4, "14 C5 A2 C7 C5 A10 A10 C3 A7 F6 C0 C10 A0"),
    (10, "2 A11 C9 C5 C2 A6 A6 C15 C5 F11 A1 A6 C0"),
    (15, "0 C0 C8 A14 A8 C11 A4 C0 A13 F11 C3 A7 C0"),
    (1, "3 C3 A1 A4 C9 C12 A10 A8 F13 C9 C7 A0 C0"),
    (4, "7 A2 A10 C3 A6 C13 C11 F1 A7 C5 A5 C9 C0"),
    (9, "5 C6 C10 A1 A12 A8 C8 C8 F11 A2 A8 C0 C0"),
    (0, "15 C9 A0 C1 C15 A9 A5 F12 C3 C2 C0 A0 A8"),
    (2, "15 C10 A9 C1 C3 A3 A13 F3 C6 C7 C0 A9 A0"),
    (10, "14 A6 A13 A3 C1 C1 C15 C7 A12 C1 A3 F3 C0"),
    (7, "4 A4 C8 A6 A2 C7 C12 A5 C4 F14 C12 C1 A0"),
)


def steps(script):
    """Yield raw (word, width, duration) pulses for a script."""
    for code in script:
        if code == "S":
            yield SPIN
            continue
        start, bridge, key = _KEYS[code]
        yield from (SPIN,)*start
        yield from ((v, w, 9) for w, v in bridge)
        yield key, 19, 13
        yield from (SPIN,)*20


def act(script, i):
    for code in script:
        i = SHIFTS[code][i]
    return i


def slot(merge, a, b):
    """Replace a by b, or exchange the two labels when merge is false."""
    if a not in PHASES or b not in PHASES:
        raise ValueError("expected phases in 0..15")
    d = (b-a) % 16
    k = 0 if d == 0 else d+8 if merge else min(d, 16-d)
    source, pattern = _CARDS[k]
    r = (source-(a if merge or d <= 8 else b)) % 16
    initial, *tokens = pattern.split()
    core = "".join(t[0] + "S"*int(t[1:]) for t in tokens)
    return "S"*(r+int(initial)) + core + "S"*(16-r)


def compile(table):
    """Compile all 16 input cases at once. No initial phase is supplied."""
    table = tuple(table)
    if len(table) != 16 or any(i not in PHASES for i in table):
        raise ValueError("expected a 16-entry map on 0..15")
    reps = [table.index(v) for v in table]
    scripts = [slot(True, i, r) for i, r in enumerate(reps) if i != r]
    output = list(PHASES)
    for i, (r, b) in enumerate(zip(reps, table)):
        if i != r:
            continue
        a = output[r]
        scripts.append(slot(False, a, b))
        output = [b if v == a else a if v == b else v for v in output]
    return tuple(scripts)


def clock(state, ticks):
    out = []
    for _ in range(ticks):
        out.append(state & 3)
        state ^= (state >> 1) | (state >> 2)
    return tuple(out)


@lru_cache(maxsize=96)
def controls(script, backend="auto"):
    """Assemble a shared block with one inverse scan on a reference shell.

    Attach each command when its time arrives on the reference trajectory.
    Invert the resulting strip up to the original shell's boundary. Neither
    the data phase nor any expected output enters this construction.
    """
    start = z = int(words()[0][0][::-1], 2)
    width = ticks = 0
    for q, w, t in steps(script):
        width += w
        ticks += t
        z = (z << w) | q
        for _ in range(t):
            z ^= (z >> 1) | (z >> 2)
    if width == 0:
        return "", ()
    face = preload(word(z, width)[:width], ticks, clock(start, ticks), backend)
    edges = clock((start << width) | int(face[::-1], 2), ticks)
    return face, edges


def supply(scripts, target="", backend="auto"):
    """Add commands to the east of an arbitrary future continuation."""
    for script in reversed(scripts):
        face, edges = controls(script, backend)
        if edges:
            target = preload(target, len(edges), edges, backend) + face
    return target


def replay(scripts, i, target="", *, right="0", backend="auto"):
    """Check each handoff and the entire final western continuation."""
    if i not in PHASES:
        raise ValueError("expected a phase in 0..15")
    west = supply(scripts, target, backend)
    row = Row(west+words()[0][i], -len(west), right=right)
    t = x = 0
    points, expect = [], []
    for script in scripts:
        face, edges = controls(script, backend)
        t += len(edges)
        x += len(edges)-len(face)
        i = act(script, i)
        shell = words()[0][i]
        points.append((t, x, len(shell)))
        expect.append(shell)
    if target:
        points.append((t, x-len(target), len(target)))
        expect.append(target)
    if not points:
        raise ValueError("expected commands or target")
    actual, got = sample(row, points, backend)
    if got != expect:
        j = next(j for j, (a, b) in enumerate(zip(got, expect)) if a != b)
        raise AssertionError((points[j], got[j], expect[j]))
    return actual, t, x, i
