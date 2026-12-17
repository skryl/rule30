"""Autonomous Siren on a growing flag train and a live ordinary control."""

from argparse import ArgumentParser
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

SPINS = 8
PERIOD = period(SPINS)
KEYS = (291166, 70467)
APPENDANTS = ("10000000", "0110", "0110", "", "0110", "0110", "0110", "")
INITIAL = {"1": 13, "10": 3, "0": 4, "": 8}
FLAG = 5
SENSOR = (2115, -884)
MESSAGE = (16992, 165)
PACKET = (2066, -877)
CLAMP = (16992, 180)
DROP = (2066, -876)
HEAD_SITES = (180, 174, 187, 199)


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


def source_step(bits, k):
    """Retire the next four source bits and compute the actual writes."""
    appends = []
    for t in range(4*k, 4*k+4):
        if not bits:
            break
        a = APPENDANTS[t % 8] if bits[0] == "1" else ""
        bits = bits[1:] + a
        appends.append(a)
    return bits, "".join(appends)


def appendant(msg):
    """Read the block emitted at this landing from the physical message."""
    if msg[9] == "1":
        return "01100110"
    if msg[7] == "1" and msg[16] == msg[18] == "0":
        return "10000000"
    return "0110" if msg[15] == "1" else ""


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


def replay(seed="1", steps=6, *, suppress=False, lost=(), left="0", right="0", backend="auto"):
    """Run first, compare to the full compiled source afterwards.

    A suppression clears the generated head on the first marked visit.
    A loss clears the first one of an actual 0110 after recording it.
    Both are optional counterfactual tests with the original seed unchanged.
    """
    if seed not in INITIAL:
        raise ValueError("expected 1, 10, 0 or the empty word")
    if suppress and (seed != "1" or steps < 2):
        raise ValueError("a suppression needs the marked visit of seed 1")
    lost = tuple(lost)
    if lost and (seed != "1" or suppress or len(set(lost)) != len(lost)
                 or any(not 3 <= k < steps for k in lost)):
        raise ValueError("erase only distinct generated packets in range")
    row = board(INITIAL[seed], steps, left=left, right=right, backend=backend)
    points, flips = [], []
    if suppress:
        flips.append((PERIOD+CLAMP[0], CLAMP[1]))
    for k in range(steps):
        t = k*PERIOD
        points.extend([(t, 0, max(WIDTHS)), (t+PACKET[0], PACKET[1], 4),
                       (t+SENSOR[0], SENSOR[1], 1), (t+MESSAGE[0], MESSAGE[1], 38)])
        if k in lost:
            flips.append((t+DROP[0], DROP[1]))
    points.append((steps*PERIOD, 0, max(WIDTHS)))
    engine, samples = sample(row, points, backend, flips=flips)
    bits = "".join(b+"000" for b in seed)
    trace = []
    for k in range(steps):
        label, packet, mark, msg = samples[4*k:4*k+4]
        i = MESSAGES.index(int(msg[::-1], 2))
        if not label.startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("launch vs message", k, i))
        raw = "".join(msg[site-MESSAGE[1]] for site in HEAD_SITES)
        empty = msg[7] == msg[18] == "1"
        if empty != (not bits) or raw != bits[:4].ljust(4, "0") or (msg[28] == "1") != (bits == "00000110"):
            raise AssertionError(("head or queued flag", k, raw, bits))
        expected = "0110" if raw == "0110" else "0000"
        if packet != expected or (mark == "1") != (expected == "0110" and k not in lost):
            raise AssertionError(("packet or receiver", k, packet, mark))
        updated, emitted = source_step(bits, k)
        if suppress and k == 1:
            if raw != "1000" or emitted != "0110":
                raise AssertionError("expected generated marked one")
            updated, emitted = bits[4:], ""
            msg = msg[:15] + "0" + msg[16:]
        if appendant(msg) != emitted:
            raise AssertionError(("appendant", k, emitted, msg))
        trace.append((i, bits, raw, emitted, packet, mark))
        bits = updated
    phases = [j for j in range(16) if samples[-1].startswith(word(PHASES[j], WIDTHS[j]))]
    if len(phases) != 1:
        raise AssertionError(("final packet", phases))
    final = word(MESSAGES[phases[0]], 38)
    end_head = "".join(final[site-MESSAGE[1]] for site in HEAD_SITES)
    if end_head != bits[:4].ljust(4, "0") or (final[7] == final[18] == "1") != (not bits):
        raise AssertionError(("final head", phases[0], bits))
    return engine, tuple(trace), bits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=INITIAL, nargs="?", default="1")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--suppress", action="store_true")
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--lose", type=int, nargs="+", default=[])
    args = parser.parse_args()
    name, rows, last = replay(args.seed, args.steps, suppress=args.suppress, lost=args.lose)
    print("visit  tick   phase  head  appended  packet  sensor  compiled source")
    for k, (i, before, head, written, packet, mark) in enumerate(rows):
        print(f"{k:5} {k*PERIOD:6} {i:7}  {head}  {written or '-':8}  {packet}  {mark:6}  {before or '-'}")
    print(f"{name}, remaining source {last or '-'}")
    if args.scan:
        edits = [(j*PERIOD+DROP[0], DROP[1]) for j in args.lose]
        if args.suppress:
            edits.append((PERIOD+CLAMP[0], CLAMP[1]))
        print("Unclocked Beacon starts", observe(INITIAL[args.seed], args.steps, flips=edits))
