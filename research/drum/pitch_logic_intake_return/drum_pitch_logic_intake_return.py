"""Replay mixed stages and the recurring three-input data lamp on one physical orbit."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.drum.pitch_logic.drum_pitch_logic import ENTRY, commands, tables
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import GAP, STOCK
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import (
    ENDINGS, MUX, START, WIDTH, WORDS, _west, compile_gate, label
)
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card
from research.general.orbits.orbits import sample
from research.penta_toll_swift.overview.penta_toll_swift import triple
from research.general.rule30.rule30 import Row


class Logic(NamedTuple):
    size: int
    update: tuple

    def commands(self):
        return commands(self.size, self.update)


class Receive(NamedTuple):
    save: tuple


class Visit(NamedTuple):
    front: int
    lamp: int
    rear: int


COPY = Logic(2, (0, 2, 0, 2))  # Move the rear to the front and clear the rear.
_PICKUP = object()


def _expand(stages):
    for stage in stages:
        if isinstance(stage, Receive):
            if len(stage.save) != 4 or any(v not in (0, 1) for v in stage.save):
                raise ValueError("need a bit for each of four register states")
            yield Logic(2, stage.save)
            yield _PICKUP
        elif isinstance(stage, (Logic, Card)):
            yield stage
        else:
            raise ValueError("unknown stage")


def _trace(table, u, stages, backend, right, emit, flips, overrides):
    if not isinstance(u, int) or u not in range(8):
        raise ValueError("expected three bits")
    i, update = compile_gate(table, emit)
    seq = START + ENDINGS[i]
    steps = []
    for stage in (Logic(2, update), *_expand(stages)):
        code = GAP if stage is _PICKUP else stage.commands()
        steps.append((len(seq)//3, len(code)//3, stage))
        seq += code
    end = len(seq)//3
    seq += tables()[0][0]
    west = _west(seq, backend)
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    packet = STOCK ^ (a << 22) ^ (c << 61) ^ ((1-d) << 99)
    row = Row(west + f"{packet:0{WIDTH}b}"[::-1], -7-len(west), "0", right)

    inputs = [(0, j, 1) for j in (15, 54, 92)]
    split = (15327, -7081, 335)
    turns = [(13*j, -26-6*j, 19) for j in range(len(seq)-1)]
    pins = {k: (17+39*k, -1-18*k, 6) for k in range(408, end+1)}
    lamps = {k: (25+39*k, -1-18*k, 1) for k in range(408, end)}
    packets = {k: (39*k, -7-18*k, 20) for k in [end]+[k for k, _, _ in steps]}
    ports = {k: (13+39*k, 9-18*k, 1) for k, _, stage in steps if stage is _PICKUP}
    points = sorted(set(inputs+[split]+turns+list(pins.values())+list(lamps.values())+
                        list(packets.values())+list(ports.values())))
    name, bits = sample(row, points, backend, flips=flips)
    raw = dict(zip(points, bits))
    if "".join(raw[p] for p in inputs) != f"{u:03b}" or int(raw[split][::-1], 2) != WORDS[u]:
        raise AssertionError(("input packet", u))
    for j, point in enumerate(turns):
        if int(raw[point][::-1], 2) != seq[j]:
            raise AssertionError(("command", j, raw[point], seq[j]))

    def read(k, expected, door=True):
        observed = int(raw[packets[k]][::-1], 2)
        if observed != ENTRY[expected]:
            raise AssertionError(("entry", k, observed, expected))
        if not door:
            return ENTRY.index(observed)
        data = raw[pins[k]]
        state = int(data[0]+data[3], 2)
        if state != expected or int(data[5]) != int(state != 3):
            raise AssertionError(("door", k, data, expected))
        return state

    state = label(i, u)
    history, signals, pickups = [], [], []
    for k, width, stage in steps:
        state = read(k, state, stage is not _PICKUP)
        history.append(state)
        front, rear = divmod(state, 2)
        samples = "".join(raw[lamps[k+j]] for j in range(width))
        signals.append(samples)
        for j in range(0 if stage is _PICKUP else 1, width):
            if raw[pins[k+j]][0] != "0":
                raise AssertionError(("unexpected pin", k+j))
        if isinstance(stage, Logic):
            for j, bit in enumerate(samples):
                if j % 5 in (2, 4):
                    high = j < 15*stage.size and state == (3 if j % 5 == 2 else 2)
                    if int(bit) != high:
                        raise AssertionError(("logic lamp", k, j, bit))
            state = stage.update[state]
        elif isinstance(stage, Card):
            trit = triple(stage.mode, rear, front)
            sent = "".join(trit[j//3] if j % 3 == stage.side else "0" for j in range(9))
            reported = str(int(stage.mode == "stop" and front and not rear))+"0"*8
            if samples[2::6] != sent or samples[3::6] != reported:
                raise AssertionError(("card lamps", k, samples[2::6], samples[3::6]))
            state = overrides.get(k, rear ^ (front & stage.toggle))
        else:
            if front or "1" in samples[2::6]+samples[3::6]:
                raise AssertionError(("pickup", k, front))
            bit = int(raw[ports[k]])
            pickups.append(bit)
            state = 2*bit+rear
    history.append(read(end, state))
    if history[1] != emit[(table >> u) & 1]:
        raise AssertionError(("gate output", u, history[1]))
    return name, history[1:], signals[1:], pickups


def mixed(table, u, stages, backend="auto", right="0", *, emit=(0, 2)):
    """Run any finite sequence of Logic, Card and Receive stages without edits."""
    return _trace(table, u, stages, backend, right, emit, (), {})


def replay(table, u, visits, backend="auto", right="0", *, writes=None, side=2):
    """Read front, last active card lamp and rear at each visit.

    The default orbit has no edits. A diagnostic writes one chosen bit just
    after the sampled lamp. Side zero is a separate negative control.
    """
    if not isinstance(visits, int) or visits < 1 or side not in (0, 2):
        raise ValueError("expected at least one visit and side zero or two")
    if not isinstance(u, int) or u not in range(8):
        raise ValueError("expected three bits")
    compile_gate(table)
    writes = {} if writes is None else dict(writes)
    if any(j not in range(visits) or v not in (0, 1) for j, v in writes.items()):
        raise ValueError("invalid diagnostic write")
    stages = (Card("choose", True, side), COPY)*visits
    value = (table >> u) & 1
    offset = 38+6*side
    flips, overrides = [], {}
    for j, v in sorted(writes.items()):
        k = 448+94*j
        if v != value:
            flips.append((25+39*(k+offset), -1-18*(k+offset)))
        if side == 2:
            value = v
            overrides[k] = v
    name, states, signals, _ = _trace(table, u, stages, backend, right, (0, 2), flips, overrides)
    seen = [Visit(states[2*j] >> 1, int(signals[2*j][offset]), states[2*j+1] & 1)
            for j in range(visits)]
    return name, seen, states[-1] >> 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=lambda x: int(x, 0), default=MUX)
    parser.add_argument("--visits", type=int, default=3)
    parser.add_argument("--write", type=int, nargs=2, metavar=("VISIT", "BIT"), action="append")
    parser.add_argument("--side", type=int, choices=(0, 2), default=2)
    parser.add_argument("--all", action="store_true", help="all 256 truth tables, eight assignments each")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    runs = 0
    for table in range(256) if args.all else (args.table,):
        for u in range(8):
            name, seen, end = replay(table, u, args.visits, args.backend, writes=args.write, side=args.side)
            if not args.all:
                print(name, f"{u:03b}", *("".join(map(str, v)) for v in seen), "next front", end)
            runs += 1
    print(name, runs, "runs passed")
