"""Replay independent record inputs, FIFO daughter cells and a stationary NAND alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.overview.forward_loom_bobbin import P, STRIDE, TABLE, X, Y
from research.forward_loom.retry.forward_loom_retry import decode as ordinary
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, SENSOR, SPATIAL, START, VERTICAL
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (ALTERNATE, ARRIVE, PERIOD, advance,
                                           pack_turn, packet)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

EXTRA = {11: ((), (2, 0, 0), False), 26: ((0, 2), (), True)}
PREPARE = (4, 1, 8, 23, 20)
PROGRAM = {
    "keep": (1, 8, 20, 8, 2, 23, 25),
    "pair": (1, 1, 4, 4, 4, 0, 20),
    "trio": (1, 0, 4, 25, 4, 2, 3),
    "rotate": (2, 6, 0, 4, 8, 6, 2),
    "mix": (0, 1, 25, 1, 3, 4, 4),
    "toggle": (1, 0, 0, 2, 3, 1, 2),
    "sense": (5, 2, 8, 8, 2, 6, 2),
    "tail": (5, 20, 11, 2, 26, 16, 2),
}
DELAY = 65+len(PREPARE)*PERIOD
ENTRY = (4, 5, 1, 6, 7, 8, 0, 3)
CODE = (3, 0, 4, 7, 2, 8, 1, 5)
REST = {4: "", 3: "000", 1: "0001000", 6: Y+"00", 8: "000100"+X,
        7: Y+"0"+Y, 5: "000100"+Y, 0: Y+Y+"0"}


def decode(op):
    return EXTRA[op] if op in EXTRA else ordinary(op)


def step(op, phase):
    pre, post, alternate = decode(op)
    return advance(post, (ALTERNATE if alternate else ARRIVE)[advance(pre, phase)])


def raw(bits):
    """The same 12-cell patch apart from the three separate input sites."""
    a, b, c = map(int, bits)
    return format(2876+64*a+b+2*c, "012b")[::-1]


def slots(phase):
    return "".join(packet(phase)[j] for j in (4, 6, 7))


def bit(x):
    return (X, Y)[int(x)]


def queue(bits, gap, offset):
    words = (P*gap).join(map(bit, bits))
    return P*((gap+1-offset) % (gap+1))+words+P*((offset-1) % (gap+1))


def plan(mode, blocks, gap, transfers):
    if mode not in ("pair", "trio", "nand") or gap < 0 or blocks < 1 or transfers < 0:
        raise ValueError("invalid mode, block count, gap or transfer count")
    if mode != "nand" and transfers:
        raise ValueError("transfers count the payload shifts before NAND")
    prefix = transfers*(gap+1)
    if mode == "nand" and prefix >= blocks:
        raise ValueError("choose enough blocks to reach NAND")
    actions = []
    for k in range(blocks):
        if mode == "nand" and k >= prefix:
            actions.append("pair" if k-prefix < 2 else "tail")
        elif k % (gap+1):
            actions.append("keep")
        else:
            actions.append("trio" if mode == "trio" else "pair")
    return tuple(actions)


@dataclass(frozen=True)
class Reference:
    actions: tuple
    phases: tuple
    records: tuple
    queues: tuple
    alarms: tuple
    flips: tuple


def reference(mode, bits, blocks, gap=0, transfers=0, edit=None):
    """Check literal tag steps against the register table, including every return."""
    actions = plan(mode, blocks, gap, transfers)
    width = 3 if mode == "trio" else 2
    if len(bits) != width or set(bits)-set("01"):
        raise ValueError(f"expected {width} binary digits")
    if edit is not None:
        trio = mode == "trio" and bits == "100" and not gap and edit % 6 == 1
        veto = mode == "nand" and not transfers and bits != "11" and edit == 4+int(bits, 2)
        if not (0 < edit < blocks and (trio or veto)):
            raise ValueError("edit 100 at block 6r+1, or the final 000 of a direct NAND")
    a, b, c = map(int, bits if width == 3 else bits+"1")
    phases = [ENTRY[4*a+b+2*c]]
    for op in PREPARE:
        phases.append(step(op, phases[-1]))
    if phases[-1] != CODE[4*a+2*b+c]:
        raise AssertionError("startup")
    tape = queue(bits, gap, 0)
    start = transfers*(gap+1) if mode == "nand" else blocks+1
    records, queues, alarms, flips = [], [], [], []
    for k in range(blocks+1):
        phase = phases[-1]
        s = slots(phase)
        records.append(s)
        if k <= start and queue(s[:width], gap, k % (gap+1)) != tape:
            raise AssertionError(("FIFO", k, s, tape))
        if k == start:
            tape = bit(s[0])+bit(s[1])+"0"
        if k >= start:
            if k == start:
                q = bit(s[0])+bit(s[1])+"0"
            elif k == start+1:
                q = bit(s[0])+"0"+bit(s[1])
            else:
                q = REST[phase]
            if q != tape or (packet(phase)[4:8] == "0110") != (not tape):
                raise AssertionError(("NAND", k, s, tape, q))
        queues.append(tape)
        if k == blocks:
            break
        if not tape:
            alarms.append(DELAY+k*STRIDE+ANCHOR)
        if edit == k:
            if s != "000" or phase != 3:
                raise AssertionError("unavailable edit")
            flips.append((DELAY+k*STRIDE, 7))
            tape, phase = (X+X+Y if mode == "trio" else REST[0]), 0
        for appendant in TABLE:
            tape = tape[1:]+(appendant if tape.startswith("1") else "")
        for op in PROGRAM[actions[k]]:
            phase = step(op, phase)
            phases.append(phase)
    return Reference(actions, tuple(phases), tuple(records), tuple(queues),
                     tuple(alarms), tuple(flips))


@lru_cache(maxsize=1)
def panel(actions, backend):
    """Work backwards only through the controls. Neither data nor edits enter here."""
    y = pack_turn(*decode(0), "", backend)
    commands = PREPARE+tuple(op for action in actions for op in PROGRAM[action])
    for op in reversed(commands):
        y = pack_turn(*decode(op), y, backend)
    return load((327684,)*5, y, backend)


@dataclass(frozen=True)
class Orbit:
    backend: str
    ticks: int
    alarms: tuple
    checks: int


def replay(mode, bits, blocks, gap=0, transfers=0, edit=None, *, backend="auto", right="0"):
    """Check a finite light cone, all register returns, and both detector words."""
    ref = reference(mode, bits, blocks, gap, transfers, edit)
    west = panel(ref.actions, backend)
    row = Row(west+raw(bits if mode == "trio" else bits+"1"), 30-len(west), right=right)
    scans = [(65+PERIOD*j, 0, packet(i)) for j, i in enumerate(ref.phases)]
    places = [(t+ANCHOR, START, len(SPATIAL)) for t, _, _ in scans[:-1]]
    dates = [DELAY+k*STRIDE+ANCHOR for k in range(blocks)]
    points = [(t, j, len(word)) for t, j, word in scans]+places
    points += [(t+u, SENSOR, 1) for t in dates for u in range(len(VERTICAL))]
    points = sorted(set(points))
    actual, words = sample(row, points, backend, flips=list(ref.flips))
    data = dict(zip(points, words))
    for t, j, word in scans:
        if data[t, j, len(word)] != word:
            raise AssertionError(("register", t, word, data[t, j, len(word)]))
    vertical = tuple(t for t in dates
                     if "".join(data[t+u, SENSOR, 1] for u in range(len(VERTICAL))) == VERTICAL)
    spatial = tuple(t for t, j, w in places if data[t, j, w] == SPATIAL)
    if spatial != ref.alarms or vertical != ref.alarms:
        raise AssertionError(("alarm", spatial, vertical, ref.alarms))
    return Orbit(actual, DELAY+STRIDE*blocks, spatial, len(points))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pair", "trio", "nand"))
    parser.add_argument("bits")
    parser.add_argument("--blocks", type=int, default=8)
    parser.add_argument("--gap", type=int, default=0)
    parser.add_argument("--transfers", type=int, default=0)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--raw", action="store_true")
    args = parser.parse_args()
    params = args.mode, args.bits, args.blocks, args.gap, args.transfers, args.edit
    try:
        r = reference(*params)
        for k, (s, q) in enumerate(zip(r.records, r.queues)):
            print(k, DELAY+k*STRIDE, s, q or "empty")
        print("alarms", r.alarms)
        if args.raw:
            print(replay(*params))
    except ValueError as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
