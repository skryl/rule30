"""One autonomous Siren command misses the first 0110 and accepts every retry."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import detect
from research.tag_relay_apex.overview.tag_relay_apex_land import LAND, TICKS as LAND_TICKS, _clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, period
from research.tag_relay_apex.siren.tag_relay_apex_siren import source_step

SPINS = 7
PERIOD = period(SPINS)
KEYS = (352397, 523775)
INITIAL = {"1": 11, "10": 2, "0": 15, "": 3}
WIRE = (1683, -784)
GATE = (1683, -785)
NEXT = (2066, -877)
SENSOR = (2115, -884)
MESSAGE = (16922, 158)
RETRY = (3*PERIOD+MESSAGE[0], MESSAGE[1]+5)


@lru_cache(maxsize=1)
def controls():
    """Synthesize the one 369-cell landing used on every visit."""
    keys = KEYS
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


def supply(target="", backend="auto"):
    face, trace = controls()
    return preload(target, LAND_TICKS, trace, backend) + face


def issue(future="", backend="auto"):
    """Preload a visit. The code is independent of the input and the visit index."""
    n = distance(SPINS)
    dist, date = 1736 + 9*n, 1500 + 10*n
    y = future
    for _ in range(SPINS):
        y = preload(y, 16, SPIN_CLOCK, backend) + word(SPIN, 23)
    y = preload(supply(y, backend), TICKS, clock(), backend)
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
    for _ in range(steps):
        future = issue(future, backend)
    return future


def board(i, steps, future="", *, left="0", right="0", backend="auto"):
    if i not in range(16):
        raise ValueError("unknown initial register")
    lower = tape(steps, future, backend)
    return Row(lower + word(PHASES[i], WIDTHS[i]), -len(lower), left, right)


def observe(i, steps, *, flips=(), backend="auto"):
    """Apply the unclocked station test at every start through the observed cone."""
    row = board(i, steps, backend=backend)
    end = steps*PERIOD-884
    if end < 1:
        raise ValueError("at least one visit needed")
    _, values = sample(row, ((t, SENSOR[1], 1) for t in range(end)), backend, flips=flips)
    column = "".join(values)
    hits = detect(column, wide=False)
    if hits != detect(column, wide=False, dense=True):
        raise AssertionError("sparse and dense detectors disagree")
    return hits


def read(msg):
    """Decode the consumed and emitted words, and the pending mark."""
    empty = msg[0] == "0" and msg[12] == "1"
    high = msg[1] == msg[28] == "1"
    flag = msg[5] == msg[16] == "1"
    head = "" if empty else "0110" if flag else "1000" if high else "0000"
    write = ("01100110" if flag else "0110" if msg[0] == msg[2] == "1"
             else "10000000" if msg[1] == msg[14] == "1" else "")
    return head, write, msg[0] == "0" and msg[4] == "1"


@dataclass(frozen=True)
class Visit:
    phase: int
    before: str
    appended: str
    gate: str
    wire: str
    forwarded: str
    high: str


def replay(seed="1", steps=6, *, left="0", right="0", backend="auto"):
    """Run Rule 30 first, then check the complete source trajectory."""
    if seed not in INITIAL or steps < 1:
        raise ValueError("expected 1, 10, 0 or the empty word and positive visits")
    row = board(INITIAL[seed], steps, left=left, right=right, backend=backend)
    points = []
    for k in range(steps):
        t = k*PERIOD
        points.extend([(t, 0, max(WIDTHS)), (t+GATE[0], GATE[1], 5),
                       (t+NEXT[0], NEXT[1], 4), (t+SENSOR[0], SENSOR[1], 1),
                       (t+MESSAGE[0], MESSAGE[1], 38)])
    points.append((steps*PERIOD, 0, max(WIDTHS)))
    engine, samples = sample(row, points, backend)
    bits = "".join(b+"000" for b in seed)
    trace = []
    for k in range(steps):
        label, strip, forwarded, high, msg = samples[5*k:5*k+5]
        phase = MESSAGES.index(int(msg[::-1], 2))
        if not label.startswith(word(PHASES[phase], WIDTHS[phase])):
            raise AssertionError(("launch vs message", k, phase))
        head, write, queued = read(msg)
        after, emitted = source_step(bits, k)
        if head != bits[:4] or write != emitted or queued != (bits == "00000110"):
            raise AssertionError(("head or write", k, bits, head, emitted, write))
        gate, wire = strip[0], strip[1:]
        if (wire == "0110") != (head == "0110"):
            raise AssertionError(("wire", k, head, wire))
        passed = bool(trace and trace[-1].wire == "0110")
        if passed != (gate == "0" and wire == "0110") or high != str(int(passed)):
            raise AssertionError(("busy gate", k, wire, gate, high))
        if forwarded != ("0110" if passed else "0000"):
            raise AssertionError(("forwarding", k, forwarded))
        trace.append(Visit(phase, bits, emitted, gate, wire, forwarded, high))
        bits = after
    phases = [j for j in range(16) if samples[-1].startswith(word(PHASES[j], WIDTHS[j]))]
    if len(phases) != 1 or read(word(MESSAGES[phases[0]], 38))[0] != bits[:4]:
        raise AssertionError(("final head", phases, bits))
    return engine, tuple(trace), bits


def diagnostic(allow=False, erase=False, *, backend="auto"):
    """Invert the busy bit and/or erase the first high of the missed packet."""
    row = board(INITIAL["1"], 4, backend=backend)
    t = 3*PERIOD+GATE[0]
    flips = ([(t, GATE[1])] if allow else []) + ([(t, WIRE[1]+1)] if erase else [])
    points = [(t, GATE[1], 5), (t+383, NEXT[1], 4), (t+432, SENSOR[1], 1)]
    _, (strip, forwarded, high) = sample(row, points, backend, flips=flips)
    if strip != "10110":
        raise AssertionError(("expected the genuine missed packet before any edit", strip))
    return forwarded, high


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=INITIAL, nargs="?", default="1")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--test-gate", action="store_true")
    args = parser.parse_args()
    name, rows, last = replay(args.seed, args.steps)
    print("visit  tick   phase  gate  wire  forwarded  high  appended  source")
    for k, r in enumerate(rows):
        print(f"{k:5} {k*PERIOD:6} {r.phase:6} {r.gate:5} {r.wire:5} {r.forwarded:10} "
              f"{r.high:5} {r.appended or '-':9} {r.before or '-'}")
    print(f"{name}, remaining source {last or '-'}")
    if args.scan:
        print("Unclocked Beacon starts", observe(INITIAL[args.seed], args.steps))
        if args.seed == "1" and args.steps >= 4:
            print("After interrupting retry", observe(INITIAL["1"], args.steps, flips=[RETRY]))
    if args.test_gate:
        for allow in (False, True):
            for erase in (False, True):
                print(f"Open gate = {allow}, erase first one = {erase}", diagnostic(allow, erase))
