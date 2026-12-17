"""Read a seven-site cyclic tag dictionary from one Rule 30 orbit.

The two landing keys are selected by the cursor alone. All register,
presence, data and empty observations are sampled after installing the row.
"""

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

SPINS = 8
PERIOD = period(SPINS)
WORDS = ("0011011", "01", "111", "011", "011011", "", "1011", "0111",
         "1", "11", "1011011", "1111", "0011", "0", "01011", "11011")
APPENDANTS = ("", "", "011")
CUT = (287969, 523775)
PRINT = (141005, 75556)
SENSOR = (2115, -884)
MESSAGE = (16992, 165)
DATA = ((1267, -619), (934, -640), (711, -603), (761, -631),
        (910, -645), (894, -639), (1302, -753))
OCCUPIED = ((696, -643), (1096, -694), (892, -640), (1078, -559),
            (763, -627), (894, -639), (1302, -753))


def step(w, k):
    """Reference cyclic tag step, with empty absorbing."""
    return w[1:] + (APPENDANTS[k % 3] if w.startswith("1") else "")


@lru_cache(maxsize=2)
def controls(printing):
    """The 369 sites differ only through the two leading 19-bit commands."""
    keys = PRINT if printing else CUT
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
    face, trace = controls(k % 3 == 2)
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


def observed(values):
    """Decode occupied bits and padded data. Only data[2] is active low."""
    occupied = "".join(values[:7])
    data = "".join(str(int(b) ^ int(j == 2)) for j, b in enumerate(values[7:]))
    length = occupied.count("1")
    if occupied != "1"*length + "0"*(7-length) or "1" in data[length:]:
        raise AssertionError(("bad occupancy or padding", occupied, data))
    return data[:length]


def replay(i, steps=6, future="", *, left="0", right="0", backend="auto"):
    """Return the measured trajectory including the final packet.

    Every sampling point is chosen before decoding any label.
    The reference tape is used only after the last sample.
    """
    row = board(i, steps, future, left=left, right=right, backend=backend)
    points = []
    for k in range(steps):
        t = PERIOD*k
        points.extend((t+u, j, 1) for u, j in OCCUPIED + DATA + (SENSOR,))
        points.append((t+MESSAGE[0], MESSAGE[1], 38))
    points.append((PERIOD*steps, 0, max(WIDTHS)))
    if future:
        points.append((PERIOD*steps, -len(future), len(future)))
    order = sorted(range(len(points)), key=points.__getitem__)
    engine, raw = sample(row, [points[k] for k in order], backend)
    values = [''] * len(points)
    for k, v in zip(order, raw):
        values[k] = v
    path = []
    for k in range(steps):
        block = values[16*k:16*(k+1)]
        w = observed(block[:14])
        if int(block[14]) != (not w) or block[15] != word(MESSAGES[WORDS.index(w)], 38):
            raise AssertionError(("marker or message", k, block))
        path.append(w)
    last = values[16*steps]
    phases = [j for j in range(16) if last.startswith(word(PHASES[j], WIDTHS[j]))]
    if len(phases) != 1:
        raise AssertionError(("end packet", phases))
    path.append(WORDS[phases[0]])
    if future and values[-1] != future:
        raise AssertionError("wrong continuation")
    if path[0] != WORDS[i] or any(step(w, k) != path[k+1] for k, w in enumerate(path[:-1])):
        raise AssertionError(("cyclic tag run", i, path))
    return engine, PERIOD*steps, tuple(path)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", choices=WORDS, nargs="?", default="1011011")
    parser.add_argument("--steps", type=int, default=6)
    args = parser.parse_args()
    name, ticks, path = replay(WORDS.index(args.initial), args.steps)
    print(f"{ticks} ticks ({name})")
    print(" → ".join(w or "ε" for w in path))
