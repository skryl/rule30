"""Stationary (0, 1, 01) on every three-bit input and its full orbit."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_land import LAND, TICKS as LAND_TICKS, _clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, period

SPINS = 7
PERIOD = period(SPINS)
WORDS = (
    ("1", "001", "11", "101", "010", "", "0", "100", None, "011", "110", "01", None, "0101", "000", "111"),
    ("0", None, "000", "1", "11", "", "110", "101", None, "00", "010", None, "10", None, "100", "01"),
    ("11", None, "001", None, "10", "", None, "011", "0", "1", "101", "00", None, None, "01", None),
)
APPENDANTS = ("0", "1", "01")
KEYS = ((506434, 70467), (16327, 523775), (248198, 7169))
SENSOR = (2115, -884)
MESSAGE = (16922, 158)
HEAD = ((797, -525), (759, -525), (702, -525))
DATA = (
    (HEAD[0], (831, -639), (761, -649), (818, -669)),
    (HEAD[1], (664, -592), (671, -637), (818, -669)),
    (HEAD[2], (662, -523), (665, -387), (818, -669)),
)
OCCUPIED = (
    ((787, -674), (749, -576), (763, -604), (818, -669)),
    ((787, -674), (711, -637), (663, -444), (818, -669)),
    ((787, -674), (662, -602), (665, -387), (818, -669)),
)


def step(w, k):
    """Reference cyclic tag step, with empty absorbing."""
    return w[1:] + (APPENDANTS[k % 3] if w.startswith("1") else "")


@lru_cache(maxsize=3)
def controls(cursor):
    """The 369 sites differ only through the two leading 19-bit commands."""
    keys = KEYS[cursor]
    train = tuple((q, 19, 13) for q in keys) + LAND[2:]
    state = MESSAGES[0]
    pieces = []
    for q, width, ticks in train:
        state, trace = _clock((state << width) | q, ticks)
        pieces.append((word(q, width), trace))
    face = ""
    for patch, trace in reversed(pieces):
        face = preload(face, len(trace), trace, "python") + patch
    raw = int(face[::-1], 2)
    _, trace = _clock(raw | (MESSAGES[0] << len(face)), LAND_TICKS)
    return face, trace


def supply(k, target="", backend="auto"):
    face, trace = controls(k % 3)
    return preload(target, LAND_TICKS, trace, backend) + face


def issue(k, future="", backend="auto"):
    """Preload a visit. Only k mod 3 and the western continuation matter."""
    n = distance(SPINS)
    dist, date = 1736 + 9*n, 1500 + 10*n
    y = future
    for _ in range(SPINS):
        y = preload(y, 16, SPIN_CLOCK, backend) + word(SPIN, 23)
    y = preload(supply(k, y, backend), TICKS, clock(), backend)
    rim = tuple(stock(75+11*t-dist-2) + 2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y + word(FACE, WIDTH)[:-2], date, rim, backend)
    result = load(west + panel(n), backend)
    if len(result) != len(future) + PERIOD:
        raise AssertionError("wrong visit width")
    return result


@lru_cache(maxsize=8)
def tape(steps, future="", backend="auto"):
    if steps < 0:
        raise ValueError("negative step count")
    for k in reversed(range(steps)):
        future = issue(k, future, backend)
    return future


def board(i, steps, future="", *, left="0", right="0", backend="auto"):
    if i not in range(16):
        raise ValueError("unknown initial register")
    lower = tape(steps, future, backend)
    return Row(lower + word(PHASES[i], WIDTHS[i]), -len(lower), left, right)


def observe(values):
    flags = "".join(values[:4])
    bits = "".join(values[4:8])
    n = flags.count("1")
    if flags != "1"*n + "0"*(4-n) or "1" in bits[n:]:
        raise AssertionError(("occupancy or padding", flags, bits))
    return bits[:n]


def replay(initial, steps=12, future="", *, left="0", right="0", backend="auto"):
    """Sample every occupied flag, zero-padded bit and message on one row."""
    if initial is None or initial not in WORDS[0]:
        raise ValueError("unknown initial word")
    i = WORDS[0].index(initial)
    row = board(i, steps, future, left=left, right=right, backend=backend)
    points = []
    for k in range(steps):
        t, p = PERIOD*k, k % 3
        points.extend((t+u, j, 1) for u, j in OCCUPIED[p] + DATA[p] + (SENSOR,))
        points.append((t+MESSAGE[0], MESSAGE[1], 38))
    points.append((PERIOD*steps, 0, max(WIDTHS)))
    if future:
        points.append((PERIOD*steps, -len(future), len(future)))
    order = sorted(range(len(points)), key=points.__getitem__)
    engine, raw = sample(row, [points[k] for k in order], backend)
    values = [""] * len(points)
    for k, v in zip(order, raw):
        values[k] = v
    path = []
    for k in range(steps):
        block = values[10*k:10*(k+1)]
        w = observe(block)
        label = WORDS[k % 3].index(w)
        if int(block[8]) != (not w) or block[9] != word(MESSAGES[label], 38):
            raise AssertionError(("marker or message", k, block))
        path.append(w)
    last = values[10*steps]
    phases = [j for j in range(16) if last.startswith(word(PHASES[j], WIDTHS[j]))]
    if len(phases) != 1:
        raise AssertionError(("end packet", phases))
    path.append(WORDS[steps % 3][phases[0]])
    if future and values[-1] != future:
        raise AssertionError("wrong continuation")
    if path[0] != initial or any(step(w, k) != path[k+1] for k, w in enumerate(path[:-1])):
        raise AssertionError(("cyclic tag run", initial, path))
    return engine, PERIOD*steps, tuple(path)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", choices=[w for w in WORDS[0] if w is not None],
                        nargs="?", default="111")
    parser.add_argument("--steps", type=int, default=12)
    args = parser.parse_args()
    name, ticks, path = replay(args.initial, args.steps)
    print(f"{ticks} ticks ({name})")
    print(" → ".join(w or "ε" for w in path))
