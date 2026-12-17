"""Replay three independent eastern receipts on a single ordinary Rule 30 orbit."""

from research import REPO_ROOT
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import re

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_logic.drum_pitch_logic import ENTRY, tables
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import CHOOSE, PAIR, STOCK
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card, MODES
from research.drum.pitch_logic_selector.drum_pitch_logic_selector import Contact
from research.general.orbits.orbits import sample
from research.penta_toll_swift.overview.penta_toll_swift import triple
from research.general.rule30.rule30 import Row


def _route():
    text = REPO_ROOT.joinpath("Rule30").joinpath("DrumPitchLogicIntakeTripleRoute.lean").read_text()
    raw = text.split("def route : List Nat := [")[1].split("]")[0]
    words = tuple(map(int, re.findall(r"\d+", raw)))
    if len(words) != 468:
        raise ValueError("unexpected third transfer length")
    return words


ROUTE = _route()
PREFIX = PAIR + CHOOSE.commands() + ROUTE
WIDTH = 20+7*len(PREFIX)
EDGE = (1471, 1619, 1560, 1472)  # indexed by 2*a+c


def _layout(program):
    if not program:
        raise ValueError("need a third card")
    return PREFIX + tuple(q for card in program for q in card.commands()) + tables()[0][0]


def install(program, u, right="0"):
    """Set sites +15, +54 and +92 separately. The west depends only on the cards."""
    if not isinstance(u, int) or u not in range(8):
        raise ValueError("expected three bits")
    west = strip(_layout(tuple(program)))
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    packet = STOCK ^ (a << 22) ^ (c << 61) ^ ((1-d) << 99)
    return Row(west + f"{packet:0{WIDTH}b}"[::-1], -7-len(west), "0", right)


def replay(program, u, backend="auto", right="0"):
    """Read every turn, pin and sampled lamp, with no interventions."""
    program = tuple(program)
    row = install(program, u, right)
    seq = _layout(program)
    cards = (CHOOSE, CHOOSE) + program
    starts = (12, 120) + tuple(330+54*i for i in range(len(program)))
    last = starts[-1]+54
    inputs = [(0, j, 1) for j in (15, 54, 92)]
    contact = (13, 9, 1)
    wake = (6786, -3139, max(EDGE)+1)
    turns = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    pins = [(17+39*k, -1-18*k, 6 if k in starts or k == last else 1) for k in range(last+1)]
    lamps = {k: (25+39*k, -1-18*k, 1) for k in range(last) if k % 6 in (2, 3)}
    packets = {k: (39*k, -7-18*k, 20) for i in starts for k in (i, i+54)}
    points = sorted(set(inputs+[contact, wake]+turns+pins+list(lamps.values())+list(packets.values())))
    name, samples = sample(row, points, backend)
    raw = dict(zip(points, samples))
    if "".join(raw[x] for x in inputs) != f"{u:03b}":
        raise AssertionError(("initial sites", u))
    a, c, d = (int(raw[x]) for x in inputs)
    if int(raw[contact]) != a or int(raw[wake][EDGE[u >> 1]]) != ((a | (1-c)) ^ d):
        raise AssertionError(("contact or hidden bit", u))
    for i, loc in enumerate(turns):
        if int(raw[loc][::-1], 2) != seq[i]:
            raise AssertionError(("control", i, seq[i], raw[loc]))
    for k, loc in enumerate(pins):
        if loc[2] == 1 and raw[loc] != "0":
            raise AssertionError(("pin", k, raw[loc]))
    for k, loc in lamps.items():
        if not any(i <= k < i+54 for i in starts) and raw[loc] != "0":
            raise AssertionError(("quiet lamp", k, raw[loc]))
    history = []
    q = 0
    for j, (card, k) in enumerate(zip(cards, starts)):
        front = (a, c, d)[j] if j < 3 else 0
        bits = raw[pins[k]]
        if bits[0]+bits[3]+bits[5] != f"{front}{q}{1-(front & q)}":
            raise AssertionError(("admission", j, bits, front, q))
        sent = "".join(raw[lamps[k+6*i+2]] for i in range(9))
        reports = "".join(raw[lamps[k+6*i+3]] for i in range(9))
        trit = triple(card.mode, q, front)
        expected = "".join(trit[i//3] if i % 3 == card.side else "0" for i in range(9))
        flag = int(card.mode == "stop" and front and not q)
        if sent != expected or reports != str(flag)+"0"*8:
            raise AssertionError(("card", j, sent, reports, expected, flag))
        history.append(Contact(front, q, reports, sent))
        after = q ^ (front & card.toggle)
        for i, label in ((k, 2*front+q), (k+54, after)):
            if int(raw[packets[i]][::-1], 2) != ENTRY[label]:
                raise AssertionError(("packet", i, raw[packets[i]], label))
        q = after
    if raw[pins[last]][::3] != f"0{q}":
        raise AssertionError(("final register", raw[pins[last]], q))
    return name, history, q, raw[wake]


def truth_tables(backend="auto", right="0"):
    """Bit u of each table is the actual reading on initial assignment u."""
    strip_point = (6994, -1539, 1023)
    column = [(t, -725, 1) for t in range(6786, 7637)]
    points = sorted(column + [strip_point])
    times, sites = [], []
    for u in range(8):
        name, data = sample(install((CHOOSE,), u, right), points, backend)
        raw = dict(zip(points, data))
        times.append("".join(raw[p] for p in column))
        sites.append(raw[strip_point])

    def collect(rows):
        codes = tuple(sum(int(bit) << i for i, bit in enumerate(bits)) for bits in zip(*rows))
        if set(codes) != set(range(256)):
            raise AssertionError(("missing truth tables", set(range(256))-set(codes)))
        return codes

    return name, collect(times), collect(sites)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--input", choices=tuple(f"{i:03b}" for i in range(8)))
    mode.add_argument("--all", action="store_true", help="all third cards and input triples")
    mode.add_argument("--tables", action="store_true", help="check all 256 functions in each location")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    if args.tables:
        name, times, sites = truth_tables(args.backend)
        print(name, len(set(times)), "column tables,", len(set(sites)), "strip tables")
        for label, code in (("AND", 0x80), ("XOR", 0x96), ("majority", 0xE8)):
            print(label, "tick", 6786+times.index(code), "strip site", -1539+sites.index(code))
    elif args.all:
        runs = 0
        for mode, toggle, side, u in product(MODES, (False, True), range(3), range(8)):
            name, _, _, _ = replay((Card(mode, toggle, side),), u, args.backend)
            runs += 1
        print(name, runs, "runs passed")
    else:
        for u in range(8) if args.input is None else [int(args.input, 2)]:
            name, history, q, _ = replay((CHOOSE,), u, args.backend)
            print(name, f"{u:03b}", " ".join(f"{e.incoming}{e.phase}" for e in history), "final phase", q)
