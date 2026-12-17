"""One stationary Bobbin FIFO command and its two-way generated-tail edit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, pop, scan
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import detect
from research.tag_relay_apex.overview.tag_relay_apex_land import LAND, TICKS as LAND_TICKS, _clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, period
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

SPINS = 10
PERIOD = period(SPINS)
MESSAGE = (3522+10*distance(SPINS), distance(SPINS)-1182)
KEYS = ((80379, 19, 13), (523775, 19, 13)) + LAND[2:]
TAPS = (0, 13, 18, 26)
STATES = {
    3: State(0, (4,)), 11: State(0, (2, 3)), 14: State(0, (3, 1)),
    6: State(1, (1,)), 7: State(1, (3,)), 5: State(2, ()),
    1: State(0, (2, 2)), 0: State(0, (2, 1)),
    4: State(0, (1, 1)), 8: State(0, (1, 2)),
}
LABELS = {v: k for k, v in STATES.items()}
CODES = {0: 3, 12: 11, 4: 14, 10: 6, 14: 7, 15: 5, 13: 1, 6: 0, 8: 4, 5: 8}


def decode(msg):
    """Only four taps are used, even for messages altered in flight."""
    key = sum((msg >> j & 1) << k for k, j in enumerate(TAPS))
    return STATES[CODES[key]]


def certificate(face, msg):
    """Recompute the western history and universal eastern K6 path."""
    z = int(face[::-1], 2) | msg << len(face)
    width, mask, path = len(face)+38, (1 << 64)-1, 0
    trace = []
    for t in range(LAND_TICKS):
        trace.append(z & 3)
        keep, mask = advance(mask, z >> (width-2) & 3)
        width += keep-2
        path |= (keep + 8*mask) << (67*t)
        z ^= (z >> 1) | (z >> 2)
    labels = [i for i in range(16) if width >= WIDTHS[i]
              and z & ((1 << WIDTHS[i])-1) == PHASES[i]]
    if len(labels) != 1:
        raise AssertionError("unrecognized landing")
    return tuple(trace), (labels[0]+SPINS) % 16, path


@lru_cache(maxsize=1)
def controls():
    state, pieces = MESSAGES[0], []
    for q, width, ticks in KEYS:
        state, trace = _clock((state << width) | q, ticks)
        pieces.append((word(q, width), trace))
    face = ""
    for patch, trace in reversed(pieces):
        face = preload(face, len(trace), trace, "python") + patch
    paths = [certificate(face, m) for m in MESSAGES]
    if len({e for e, _, _ in paths}) != 1:
        raise AssertionError("input-dependent western history")
    return face, paths[0][0], tuple(i for _, i, _ in paths), tuple(p for _, _, p in paths)


def issue(future="", backend="auto"):
    """One fixed command, independent of the initial tape and every read."""
    n = distance(SPINS)
    west = future
    for _ in range(SPINS):
        west = preload(west, 16, SPIN_CLOCK, backend) + word(SPIN, 23)
    face, edges, _, _ = controls()
    west = preload(west, LAND_TICKS, edges, backend) + face
    west = preload(west, TICKS, clock(), backend) + word(FACE, WIDTH)[:-2]
    x = 75-(1736+9*n)-2
    rim = tuple(stock(x+11*t) + 2*stock(x+11*t+1) for t in range(101))
    result = load(preload(west, 1500+10*n, rim, backend) + panel(n), backend)
    if len(result) != len(future)+PERIOD:
        raise AssertionError("wrong command width")
    return result


@lru_cache(maxsize=20)
def tape(steps, future="", backend="auto"):
    if steps < 0:
        raise ValueError("negative visit count")
    if not steps:
        return future
    return issue(tape(steps-1, future, backend), backend)


def board(seed, steps, future="", *, right="0", backend="auto"):
    initial = scan(0, seed)
    if initial not in LABELS:
        raise ValueError("initial FIFO state outside the ten-state dictionary")
    i = LABELS[initial]
    lower = tape(steps, future, backend)
    return Row(lower + word(PHASES[i], WIDTHS[i]), -len(lower), right=right)


@dataclass(frozen=True)
class Trial:
    labels: tuple
    before: tuple
    after: tuple
    tests: tuple
    dates: tuple
    hits: tuple
    column: str


def replay(seed="00001", steps=6, *, flip=None, right="0", backend="auto"):
    """Record one packed orbit, optionally changing just one generated cell."""
    if steps < 1 or (flip is not None and flip not in range(steps)):
        raise ValueError("expected positive visit count and in-range flip")
    future = "011010"
    row = board(seed, steps+1, future, right=right, backend=backend)
    end = steps*PERIOD+3285
    z = int(cone(row, row.start, end+216)[::-1], 2)
    column = bytearray(end)
    boundary, messages = [], []
    for t in range(end):
        n, s = divmod(t, PERIOD)
        origin = -row.start-t
        if s == 0:
            boundary.append(z >> origin & ((1 << max(WIDTHS))-1))
            if n == steps:
                west = tape(1, future, backend)
                if origin != len(west) or z & ((1 << origin)-1) != int(west[::-1], 2):
                    raise AssertionError("western continuation changed")
        if s == MESSAGE[0]:
            j = origin+MESSAGE[1]
            msg = z >> j & ((1 << 38)-1)
            if n == flip:
                z ^= 1 << j
            messages.append((msg, z >> j & ((1 << 38)-1)))
        column[t] = 48 + (z >> (origin-884) & 1)
        z ^= (z >> 1) | (z >> 2)

    # All later source decisions, comparison dates and labels are computed
    # only after the physical replay. A diagnostic edit changes the FIFO,
    # so the literal unedited binary source is checked up to the edit.
    state = scan(0, seed)
    raw, date = seed, 0
    labels, before, after, tests, dates, hits = [], [], [], [], [], []
    for n, (a, b) in enumerate(messages):
        i = LABELS[state]
        if a != MESSAGES[i] or boundary[n] & ((1 << WIDTHS[i])-1) != PHASES[i]:
            raise AssertionError(("wrong controller state", n, i))
        if date is not None and scan(date, raw) != state:
            raise AssertionError(("raw source mismatch", n, raw, date))
        dates.append(date)
        labels.append(i)
        before.append(decode(a))
        after.append(decode(b))
        tests.append((a & 1, a >> 22 & 1))
        if state.ones:
            if tests[-1] != (state.ones[1:] == (2,), state.ones[0] == 3):
                raise AssertionError(("wrong raw flags", n, tests[-1]))
        else:
            hits.append(PERIOD*n+2109)
        if before[-1] != state:
            raise AssertionError(("wrong tap state", n))
        if n == flip:
            if i not in (1, 11):
                raise ValueError("flip requires a 22 or 23 FIFO")
            if a ^ b != 1 or after[-1] != STATES[12-i]:
                raise AssertionError(("not a rear-slot interchange", n))
            date = None
        elif after[-1] != state:
            raise AssertionError(("unrequested edit", n))
        if date is not None and state.ones:
            k = raw.index("1")
            raw = raw[k+1:] + TABLE[(date+k) % 5]
            date += k+1
        state = pop(after[-1]) if after[-1].ones else after[-1]
    i = LABELS[state]
    if boundary[-1] & ((1 << WIDTHS[i])-1) != PHASES[i]:
        raise AssertionError("wrong final landing")
    column = column.decode("ascii")
    for dense in (False, True):
        found = detect(column, wide=False, dense=dense)
        if found != tuple(hits):
            raise AssertionError(("unexpected report", dense, found, hits))
    return Trial(tuple(labels), tuple(before), tuple(after), tuple(tests),
                 tuple(dates), tuple(hits), column)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", nargs="?", default="00001")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    try:
        a = replay(args.seed, args.steps, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print("visit  label  q  FIFO   after   x179 x201   source date")
    for k, i in enumerate(a.labels):
        u = "".join(map(str, a.before[k].ones)) or "-"
        v = "".join(map(str, a.after[k].ones)) or "-"
        print(f"{k:5} {i:6} {a.before[k].write:2}  {u:6} {v:6} "
              f"{a.tests[k][0]:5} {a.tests[k][1]:4}   {a.dates[k]}")
    print("Unclocked alarm starts", a.hits)
