"""Bobbin NAND on two independent initial cells, with a complete binary tape decoder."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, X, Y
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import raw
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import detect
from research.tag_relay_apex.bobbin.tag_relay_apex_bobbin import PERIOD, controls, tape
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

START, WIDTH, LEFT = 468, 14, 6181
PAIRS = tuple(product((False, True), repeat=2))
ACTIVE = (7, 6, 14, 4, 8, 1, 0, 5)

# Every entry is a fixed word of the corresponding source configuration.
# The observer never executes a tag command or supplies a control signal.
CONTENTS = {
    0: ('0010001000', '010001000', '10001000', '000100001000', '00100001000'),
    1: ('0010000100', '010000100', '10000100', '000010001000', '00010001000'),
    4: ('0100001000', '100001000', '0000100000100', '000100000100', '00100000100'),
    5: ('00', '0', '', '', ''),
    6: ('010000', '10000', '000000100', '00000100', '0000100'),
    7: ('000100', '00100', '0100', '100', '000'),
    8: ('0100000100', '100000100', '0000010000100', '000010000100', '00010000100'),
    9: ('0001000010', '001000010', '01000010', '1000010', '0000100'),
    10: ('0001001000', '001001000', '01001000', '1001000', '0010000'),
    11: ('0010000010', '010000010', '10000010', '000001001000', '00001001000'),
    12: ('0010001000', '010001000', '10001000', '000100001000', '00100001000'),
    14: ('0001001000', '001001000', '01001000', '1001000', '0010000'),
}


def seed(a, b):
    return (Y if a else B) + (X if b else B)


def packet(a, b):
    return 11416 + 32*int(a) + int(b)


def time(command):
    k, j = divmod(command, 5)
    return j if k == 0 else START-2+PERIOD*(k-1)+j


def certificate(a, b):
    face, edges, _, _ = controls()
    z = int(face[::-1], 2) | packet(a, b) << len(face)
    width, mask, path = len(face)+WIDTH, (1 << 64)-1, 0
    for t, edge in enumerate(edges):
        if z & 3 != edge:
            raise AssertionError(("input-dependent western history", t))
        keep, mask = advance(mask, z >> (width-2) & 3)
        width += keep-2
        path |= (keep + 8*mask) << (67*t)
        z ^= z >> 1 | z >> 2
    labels = [i for i in range(16) if width >= WIDTHS[i]
              and z & ((1 << WIDTHS[i])-1) == PHASES[i]]
    if len(labels) != 1:
        raise AssertionError("missing landing")
    return (labels[0]+13) % 16, path


def evolve(z, n):
    for _ in range(n):
        z ^= z >> 1 | z >> 2
    return z


@lru_cache(maxsize=1)
def dictionary():
    patch = int(controls()[0][::-1], 2)
    tag, opener = {}, {}
    for j in range(5):
        for i in ACTIVE:
            tag[evolve(PHASES[i], j) >> (4-j) & 1023] = (i, j)
        tag[evolve(patch, j+2) >> (171-j) & 1023] = (15, j)
        for k, (a, b) in enumerate(PAIRS):
            opener[evolve(packet(a, b), j) & 63] = 9+k
    if len(tag) != 45 or len(opener) != 20:
        raise AssertionError("ambiguous row code")
    return tag, opener


def decode(near, far):
    """Use current cells 2..15 and 200..209. No tick or input parameters."""
    tag, opener = dictionary()
    i, j = tag[evolve(near, 2) & 1023]
    if i == 15:
        i = opener[far >> j & 63]
    return min(j, 2) if i == 5 else j, CONTENTS[i][j]


@lru_cache(maxsize=8)
def west(turns, backend):
    y = tape(turns+1, "011010", backend)
    for _ in range(13):
        y = preload(y, 16, SPIN_CLOCK, backend) + word(SPIN, 23)
    face, edges, _, _ = controls()
    return preload(y, len(edges), edges, backend) + face


def board(a, b, turns=4, *, right="0", backend="auto"):
    if turns < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits and a nonnegative visit count")
    w = west(turns, backend)
    return Row(w + word(packet(a, b), WIDTH), 200-len(w), right=right)


@lru_cache(maxsize=3)
def marker(backend="auto"):
    return load(panel(349), backend)[-LEFT:] + word(PHASES[5], WIDTHS[5])


@dataclass(frozen=True)
class Report:
    source: str
    samples: tuple
    labels: tuple
    stamps: tuple
    events: tuple


def replay(a, b, turns=4, *, right="0", backend="auto"):
    """Evolve one unedited row. Check both detectors on every tick."""
    row = board(a, b, turns, right=right, backend=backend)
    pattern = marker(backend)
    stamp = int(pattern[::-1], 2)
    west_mask = (1 << len(pattern))-1
    stop = START+PERIOD*turns
    end = stop+2109+3286
    z = int(cone(row, row.start, end+214)[::-1], 2)
    stamps, windows, rings = [], [], []
    column = bytearray(end)
    observe = {time(k) for k in range(5*(turns+2))}
    for t in range(end):
        origin = -row.start-t
        if t in observe:
            windows.append((t, z >> (origin+2) & 16383, z >> (origin+200) & 1023))
        if t >= START and (t-START) % PERIOD == 0:
            rings.append(z >> origin & ((1 << 38)-1))
        if t == stop:
            lower = tape(1, "011010", backend)
            if origin != len(lower) or z & ((1 << origin)-1) != int(lower[::-1], 2):
                raise AssertionError("western continuation changed")
        if z >> origin & ((1 << 29)-1) == PHASES[5]:
            if z >> (origin-LEFT) & west_mask == stamp:
                stamps.append(t)
        column[t] = 48 + (z >> (origin-884) & 1)
        z ^= z >> 1 | z >> 2

    # Both sensors and every aperture are checked only after the last tick.
    source = seed(a, b)
    reference = raw(source, len(windows))
    samples = []
    for k, (t, left, right_bits) in enumerate(windows):
        pc, w = decode(left, right_bits)
        if (pc, w) != (k % 5, reference[k]):
            raise AssertionError(("wrong command", k, t, pc, w, reference[k]))
        samples.append((t, pc, w))
        if not w:
            break
    i = certificate(a, b)[0]
    table = controls()[2]
    labels = []
    for register in rings:
        if register & ((1 << WIDTHS[i])-1) != PHASES[i]:
            raise AssertionError(("wrong return", i))
        labels.append(i)
        i = table[i]
    expected = tuple(START+PERIOD*k for k in range(turns+1)
                     if not (a and b) and k >= 1+2*a+b)
    if tuple(stamps) != expected:
        raise AssertionError(("false or missing static detector", stamps, expected))
    for dense in (False, True):
        events = detect(column.decode("ascii"), wide=False, dense=dense)
        if events != tuple(t+2109 for t in stamps):
            raise AssertionError(("unclocked column disagreement", events))
    return Report(source, tuple(samples), tuple(labels), tuple(stamps), events)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=4)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    for a, b in PAIRS:
        r = replay(a, b, args.turns)
        print(int(a), int(b), r.source, "phases", r.labels, "static detections", r.stamps)
        if args.details:
            for k, (t, phase, w) in enumerate(r.samples):
                print(f"  {k:2}  t={t:7}  pc={phase}  {w or '-'}")
