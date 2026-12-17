"""Replay a repeated eastern pickup or two independent ordinary admissions."""

from research import REPO_ROOT
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import re

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_logic.drum_pitch_logic import ENTRY, NAND, check, script, tables
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card, MODES
from research.drum.pitch_logic_selector.drum_pitch_logic_selector import Contact
from research.general.orbits.orbits import sample
from research.penta_toll_swift.overview.penta_toll_swift import triple
from research.general.rule30.rule30 import Row

ROOT = REPO_ROOT.joinpath("Rule30")
CHOOSE = Card("choose", True, 0)


def _commands():
    """Only the western words and the fixed initial stock come from Lean."""
    data = (ROOT / "DrumPitchLogicIntake.lean").read_text()
    first = int(data.split("def first :=")[1].splitlines()[0])
    words = data.split("def line : List Nat := [")[1].split("] ++ codes [")
    line = tuple(map(int, words[0].split(",")))
    ops = tuple(map(int, words[1].split("]")[0].split(",")))
    gap = (first,) + line + tuple(q for op in ops for q in tables()[0][op])
    data = (ROOT / "DrumPitchLogicIntakePairTable.lean").read_text()
    stock = int(data.split("def stock :=")[1].splitlines()[0], 16)
    route = tuple(map(int, re.findall(r"\d+", data.split("def route : List Nat := [")[1].split("]")[0])))
    if len(gap) != 36 or len(route) != 162:
        raise ValueError("unexpected intake or second transfer length")
    return gap, route, stock


GAP, ROUTE, STOCK = _commands()
PAIR = GAP + CHOOSE.commands() + ROUTE


def _layout(program, pair):
    if not program:
        raise ValueError("need a nonempty program")
    if pair:
        seq = PAIR + tuple(q for card in program for q in card.commands())
        starts = (12,) + tuple(120+54*j for j in range(len(program)))
    else:
        seq = tuple(q for card in program for q in GAP+card.commands())
        starts = tuple(12+66*j for j in range(len(program)))
    return seq + tables()[0][0], starts


def _install(seq, u, right, pair):
    if not isinstance(u, int) or u not in range(4):
        raise ValueError("expected two bits")
    west = strip(seq)
    a, b = divmod(u, 2)
    if pair:
        packet, width = STOCK ^ (a << 22) ^ (b << 61), 2540
    else:
        packet, width = ENTRY[b] | ((8+4*a) << 20), 26
    return Row(west + f"{packet:0{width}b}"[::-1], -7-len(west), "0", right)


def install(program, u, right="0", *, pair=False):
    """With pair=True the two literal sites are +15 and +54."""
    return _install(_layout(tuple(program), pair)[0], u, right, pair)


def write(size, program, u, backend="auto", right="0"):
    """Feed the two arrivals directly into a sequence of two-bit updates."""
    program = tuple(tuple(f) for f in program)
    row = _install(PAIR + script(size, program), u, right, True)
    a, c = divmod(u, 2)
    before = [((0, 15, 1), str(a)), ((0, 54, 1), str(c)), ((13, 9, 1), str(a)),
              ((485, -214, 1), "0"), ((2574, -644 if a else -657, 1), str((1-a) ^ c))]
    before.extend(((13*i, -26-6*i, 19), f"{q:019b}"[::-1]) for i, q in enumerate(PAIR))
    for k in range(120):
        before.append(((17+39*k, -1-18*k, 1), str(a if k == 12 else 0)))
        if k % 6 in (2, 3):
            before.append(((25+39*k, -1-18*k, 1), str(a if k == 50 else 0)))
    return check(row, size, program, 2*c+a, backend, start=(4697, -2160), upstream=before)


def replay(program, u, backend="auto", right="0", *, pair=False, invert=()):
    """Record every sample in one raw light cone.

    The repeated version reads whichever cells are there. Each optional
    diagnostic toggles one of those cells just after it was sampled.
    The two-admission version receives the two initial bits without edits.
    """
    program, invert = tuple(program), set(invert)
    if (pair and invert) or any(j not in range(len(program)) for j in invert):
        raise ValueError("choose intake indices in a repeated program")
    seq, starts = _layout(program, pair)
    row = _install(seq, u, right, pair)
    cards = (CHOOSE,)+program if pair else program
    last = starts[-1]+54
    contacts = [(13+2574*j, 9-1188*j, 1) for j in range(1 if pair else len(program))]
    turns = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    pins = [(17+39*k, -1-18*k, 6 if k in starts or k == last else 1) for k in range(last+1)]
    lamps = {k: (25+39*k, -1-18*k, 1) for k in range(last) if k % 6 in (2, 3)}
    packets = {k: (39*k, -7-18*k, 20) for i in starts for k in (i, i+54)}
    original = [(0, 15, 1)]
    if pair:
        original.extend(((0, 54, 1), (2574, -1195, 552)))
    points = sorted(set(original+turns+pins+contacts+list(lamps.values())+list(packets.values())))
    name, data = sample(row, points, backend, flips=[contacts[i][:2] for i in sorted(invert)])
    raw = dict(zip(points, data))
    a, b = divmod(u, 2)
    if int(raw[original[0]]) != a or int(raw[contacts[0]]) != a:
        raise AssertionError(("first source", a))
    wake = None
    if pair:
        wake = raw[original[2]]
        if int(raw[original[1]]) != b or int(wake[551 if a else 538]) != ((1-a) ^ b):
            raise AssertionError(("second source", b))
    for i, loc in enumerate(turns):
        if int(raw[loc][::-1], 2) != seq[i]:
            raise AssertionError(("control", i, seq[i], raw[loc]))
    for k, loc in enumerate(pins):
        if loc[2] == 1 and raw[loc] != "0":
            raise AssertionError(("pin", k, raw[loc]))
    for k, loc in lamps.items():
        if not any(i <= k < i+54 for i in starts) and raw[loc] != "0":
            raise AssertionError(("quiet lamp", k, raw[loc]))
    q = 0 if pair else b
    history = []
    for j, (card, k) in enumerate(zip(cards, starts)):
        front = ((a, b)[j] if j < 2 else 0) if pair else int(raw[contacts[j]]) ^ (j in invert)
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
    return name, history, q, wake


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", choices=("00", "01", "10", "11"), default="11")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--repeat", action="store_true", help="repeat the 12-block intake before each card")
    mode.add_argument("--write", action="store_true", help="run two programmable NAND updates after pickup")
    parser.add_argument("--all", action="store_true", help="all repeated cards or, with --write, all updates")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    if args.write and args.all:
        runs = 0
        for update in product(range(4), repeat=4):
            for u in range(4):
                name, _ = write(2, (update,), u, args.backend)
                runs += 1
        print(name, runs, "runs passed")
    elif args.write:
        name, trace = write(2, (NAND, NAND), int(args.input, 2), args.backend)
        print(name, "front/rear", " -> ".join(f"{v:02b}" for v in trace))
    elif args.all:
        runs = 0
        for mode, toggle, side, u in product(MODES, (False, True), range(3), range(4)):
            program = (Card(mode, toggle, side), CHOOSE)
            name, h, _, _ = replay(program, u, args.backend)
            _, g, _, _ = replay(program, u, args.backend, "1")
            if h != g:
                raise AssertionError(("right continuation", program, u, h, g))
            runs += 2
        print(name, runs, "runs passed")
    else:
        cards = (CHOOSE,)*4 if args.repeat else (CHOOSE,)
        name, history, q, _ = replay(cards, int(args.input, 2), args.backend, pair=not args.repeat)
        print(name, "front/rear", " ".join(f"{e.incoming}{e.phase}" for e in history), "final phase", q)
        for i, event in enumerate(history):
            print(i, "reports", event.reports, "data", event.sends)
