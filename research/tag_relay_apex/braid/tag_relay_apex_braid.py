"""Two independent Bobbin input sites and a literal regenerated head on Apex."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X, Y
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

KEYS = ((328834, 7169), (248087, 7169), (319352, 523775), (17382, 70467), (264234, 70467))
SPINS = (9, 9, 9, 12, 14)
LABELS = (
    (10, 2, 8, 7, 14, 0, 9, 12, 5),
    (15, 13, 9, 6, 7, 1, 11, 3, 5),
    (12, 3, 1, 4, 13, 14, 8, 4, 5),
    (10, 7, 3, 15, 9, 14, 0, 15, 5),
    (10, 2, 15, 14, 7, 9, 12, 14, 5),
)
WORDS = ("00000", X, Y, "01100", Y+X, X+X, X+Y, Y+Y, "")
EAST = {"00": "11101010110011001", "10": "01000010011101100",
        "01": "11000001100100010", "11": "01111000100010110"}
APERTURE = 156
PRELUDE = 12532
OPENING = 346


def message(k):
    n = distance(SPINS[k % 5])
    return 3522+10*n, n-1182


def tick(tape, k):
    return tape[1:] + (TABLE[k % 5] if tape.startswith("1") else "")


@lru_cache(maxsize=5)
def dictionary(k):
    """The static phase dictionary uses only a byte of each spatial packet."""
    values = {}
    for i, bits in zip(LABELS[k], WORDS):
        for cursor in range(k):
            bits = tick(bits, cursor)
        v = word(MESSAGES[i] & 255, 8)
        if values.setdefault(v, bits) != bits:
            raise AssertionError("nonunique byte")
    return values


@lru_cache(maxsize=6)
def controls(k):
    """Build a western command from its keys without any live input."""
    if k == -1:
        train = ((12467, 19, 10),) + ((SPIN, 23, 16),)*21
        state, ticks = 2, OPENING
    else:
        train = tuple((q, 19, 13) for q in KEYS[k]) + LAND[2:]
        state, ticks = MESSAGES[0], LAND_TICKS
    seed = state
    blocks = []
    for q, width, duration in train:
        state, trace = _clock((state << width) | q, duration)
        blocks.append((word(q, width), trace))
    face = ""
    for patch, trace in reversed(blocks):
        face = preload(face, len(trace), trace, "python") + patch
    _, trace = _clock(int(face[::-1], 2) | (seed << len(face)), ticks)
    return face, trace


def supply(k, future="", backend="auto"):
    face, trace = controls(k)
    return preload(future, len(trace), trace, backend) + face


def launch(n, target, backend):
    dist, date = 1736+9*n, 1500+10*n
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    return load(preload(target[:-2], date, rim, backend)+panel(n), backend)


def issue(k, future="", backend="auto"):
    s = SPINS[k]
    y = future
    for _ in range(s):
        y = preload(y, 16, SPIN_CLOCK, backend)+word(SPIN, 23)
    y = preload(supply(k, y, backend), TICKS, clock(), backend)
    lower = launch(distance(s), y+word(FACE, WIDTH), backend)
    if len(lower) != len(future)+period(s):
        raise AssertionError("wrong landing width")
    return lower


@lru_cache(maxsize=12)
def tape(steps, future="", backend="auto"):
    if steps < 0:
        raise ValueError("negative step count")
    for k in reversed(range(steps)):
        future = issue(k % 5, future, backend)
    return supply(-1, future, backend)


def packet(pair):
    if pair not in EAST:
        raise ValueError("supply two bits")
    return "01"+pair[1]+"110"+pair[0]


def board(pair, steps, *, generated=False, future="", left="0", right="0", backend="auto"):
    """At ordinary start, only x=162 (a) and x=158 (b) vary between pairs."""
    data = packet(pair)
    y = tape(steps, future, backend)
    if generated:
        y = launch(1037, y, backend)
        return Row(y + word(PHASES[5], WIDTHS[5]) + EAST[pair], -len(y), left, right)
    return Row(y + data, APERTURE-len(y), left, right)


@dataclass(frozen=True)
class Report:
    engine: str
    steps: tuple
    queues: tuple
    heads: str
    intervention: tuple | None


def replay(pair, steps=10, *, generated=False, clear=False, future="", backend="auto"):
    """Check individual commands in one ordinary Rule 30 light cone.

    The optional comparison changes one generated high on the X input.
    Observations of the edited tick itself precede the intervention.
    """
    if clear and (pair != "10" or steps < 8):
        raise ValueError("the generated daughter edit requires pair 10 and at least eight commands")
    x = board(pair, steps, generated=generated, future=future, backend=backend)
    t = PRELUDE if generated else 0
    windows = [(t, APERTURE, 7)]
    times, edit = [], None
    t += OPENING
    for n in range(steps):
        dt, origin = message(n)
        times.append(t)
        windows += [(t, 0, 38), (t+2115, -884, 1), (t+dt, origin, 38)]
        if clear and n == 7:
            edit = (t+dt, origin+2)
        t += period(SPINS[n % 5])
    windows.append((t, 0, 38))
    if future:
        windows.append((t, -len(future), len(future)))
    engine, samples = sample(x, windows, backend, flip=edit)
    if samples[0] != packet(pair) or (future and samples[-1] != future):
        raise AssertionError("bad aperture or released western continuation")
    bits = "0"+pair+"00"
    queues, heads = [], []
    for n in range(steps+1):
        k = n % 5
        phase = samples[1+3*n]
        i = next((j for j in set(LABELS[k])
                  if phase.startswith(word(PHASES[j], WIDTHS[j]))), None)
        if i is None:
            raise AssertionError(("unrecognized phase", n, phase))
        frame = word(MESSAGES[i], 38)
        if n != steps:
            mark, actual = samples[2+3*n:4+3*n]
            if mark != str(int(not bits)) or actual != frame:
                raise AssertionError(("message or empty pulse", n, actual, frame, mark))
            heads.append(actual[2])
            if actual[2] != (bits or "0")[0]:
                raise AssertionError(("head", n, bits, actual[2]))
            frame = actual
        decoded = dictionary(k)[frame[:8]]
        if decoded != bits:
            raise AssertionError(("queue", n, decoded, bits))
        queues.append(decoded)
        bits = bits[1:] if clear and n == 7 else tick(bits, n)
    return Report(engine, tuple(times+[t]), tuple(queues), "".join(heads), edit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", choices=tuple(EAST), nargs="?", default="11")
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--generated", action="store_true")
    parser.add_argument("--clear", action="store_true")
    opts = parser.parse_args()
    result = replay(opts.pair, opts.steps, generated=opts.generated, clear=opts.clear)
    for n, (t, q) in enumerate(zip(result.steps, result.queues)):
        print(f"{n:3}  tick {t:7}  {q or 'empty'}")
    if result.intervention:
        print("single edit", result.intervention)
