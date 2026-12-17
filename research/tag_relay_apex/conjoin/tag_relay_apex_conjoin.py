"""Adjacent literal inputs for Bobbin 010a0000b with exhaustion equal to AND."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.overview.forward_loom_bobbin import X
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.braid.tag_relay_apex_braid import launch, tick
from research.tag_relay_apex.overview.tag_relay_apex_land import LAND, TICKS as LAND_TICKS, _clock
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, period

KEYS = (
    (228525, 7169), (207652, 75556), (23202, 70467), (85336, 70467), (255473, 523775),
    (42074, 70467), (103835, 70467), (10836, 70467), (446084, 523775), (189329, 273465),
)
SPINS = (7, 5, 4, 0, 1, 0, 1, 3, 7, 4)
LABELS = (
    (5, 14, 0, 1, 10, 6, 12, 15, 2),
    (5, 9, 11, 7, 3, 4, 13, 8, 2),
    (5, 12, 6, 10, 15, 14, 1, 2, 5),
    (5, 0, 7, 1, 3, 12, 14, 6, 5),
    (5, 0, 1, 12, 10, 15, 14, 6, 5),
    (5, 0, 12, 15, 1, 10, 14, 2, 5),
    (5, 0, 14, 15, 10, 4, 1, 12, 5),
    (5, 10, 14, 1, 6, 10, 13, 2, 5),
    (5, 12, 6, 3, 11, 12, 6, 4, 5),
    (5, 0, 2, 2, 1, 0, 2, 6, 5),
)
PAIRS = ("00", "10", "01", "11")
WORDS = ("", "010000000", "010100000", "010000001", "010100001", "0100", X, X+"0", "00")
OPENING = 234
EDIT = (152498, 165)
OUTPUT = (376109, -884)


@lru_cache(maxsize=10)
def dictionary(k):
    result = {}
    for i, bits in zip(LABELS[k], WORDS):
        for n in range(k):
            bits = tick(bits, n)
        packet = word(MESSAGES[i] & 255, 8)
        if result.setdefault(packet, bits) != bits:
            raise AssertionError("inconsistent byte")
    return result


@lru_cache(maxsize=11)
def controls(k):
    """Produce the fixed opening or one of the ten fixed phase keys."""
    if k == -1:
        train = ((44675, 18, 10),) + ((SPIN, 23, 16),)*14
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


def supply(k, future, backend):
    face, trace = controls(k)
    return preload(future, len(trace), trace, backend) + face


@lru_cache(maxsize=6)
def tape(steps, future="", backend="auto"):
    """The only program argument is the requested finite light cone."""
    if steps < 0:
        raise ValueError("negative command count")
    for n in reversed(range(steps)):
        k = n % 10
        for _ in range(SPINS[k]):
            future = preload(future, 16, SPIN_CLOCK, backend) + word(SPIN, 23)
        future = preload(supply(k, future, backend), TICKS, clock(), backend)
        future = launch(distance(SPINS[k]), future + word(FACE, WIDTH), backend)
    return supply(-1, future, backend)


def board(pair, steps, *, future="", left="0", right="0", backend="auto"):
    if pair not in PAIRS:
        raise ValueError("supply two bits")
    lower = tape(steps, future, backend)
    return Row(lower+"0100"+pair+"11", 106-len(lower), left, right)


@dataclass(frozen=True)
class Report:
    engine: str
    times: tuple
    queues: tuple
    heads: str
    empty: str


def replay(pair, steps=23, *, flip=False, future="", backend="auto"):
    """Sample the unmodified orbit or exchange the command-eight head for a=1."""
    if flip and (pair not in ("10", "11") or steps < 9):
        raise ValueError("head exchange requires 10 or 11 and at least nine commands")
    x = board(pair, steps, future=future, backend=backend)
    times, windows, t = [], [], OPENING
    for n in range(steps):
        s = SPINS[n % 10]
        d = distance(s)
        times.append(t)
        windows += [(t, 0, 38), (t+2115, -884, 1), (t+3522+10*d, d-1182, 38)]
        t += period(s)
    windows.append((t, 0, 38))
    if future:
        windows.append((t, -len(future), len(future)))
    engine, data = sample(x, windows, backend, flip=EDIT if flip else None)
    if future and data[-1] != future:
        raise AssertionError("western release")
    bits = "010"+pair[0]+"0000"+pair[1]
    queues, heads, alarms = [], [], []
    for n in range(steps+1):
        k = n % 10
        i = next((v for v in set(LABELS[k]) if data[3*n].startswith(word(PHASES[v], WIDTHS[v]))), None)
        if i is None:
            raise AssertionError(("unrecognized landing", n))
        packet = word(MESSAGES[i], 38)
        if n < steps:
            alarm, actual = data[3*n+1:3*n+3]
            if alarm != str(int(not bits)) or packet != actual or actual[7] != (bits or "0")[0]:
                raise AssertionError(("message or empty pulse", n, bits, actual, alarm))
            heads.append(actual[7])
            alarms.append(alarm)
            packet = actual
        q = dictionary(k)[packet[:8]]
        if q != bits:
            raise AssertionError(("queue", n, q, bits))
        queues.append(q)
        if flip and n == 8:
            bits = str(1-int(bits[0])) + bits[1:]
        bits = tick(bits, n)
    return Report(engine, tuple(times+[t]), tuple(queues), "".join(heads), "".join(alarms))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", choices=PAIRS, nargs="?")
    parser.add_argument("--steps", type=int, default=23)
    parser.add_argument("--flip", action="store_true")
    opts = parser.parse_args()
    cases = [opts.pair] if opts.pair else (("10", "11") if opts.flip else PAIRS)
    for case in cases:
        report = replay(case, opts.steps, flip=opts.flip)
        if opts.pair:
            for n, (t, q) in enumerate(zip(report.times, report.queues)):
                print(f"{n:3} tick {t:7}  {q or 'empty'}")
        print(case, "heads", report.heads, "empty", report.empty, flush=True)
