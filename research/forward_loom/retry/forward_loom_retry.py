"""Replay a literal 0110 sender, a separately clocked receiver and optional erasures."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_bobbin.overview.forward_loom_bobbin import (DRAIN, P, PHASE, STRIDE, TABLE, W, X, order,
                                 span, split)
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, SENSOR, SPATIAL, START, VERTICAL
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (ALTERNATE, ARRIVE, PERIOD, advance,
                                           expand, pack_turn, packet)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

EXTRA = {20: ((0,), (0, 0, 0), True), 25: ((0, 0, 0, 0), (), True)}
QUIET = {1: (1, 8, 20, 8, 2, 23, 25), 4: (16, 23, 8, 3, 23, 4, 8),
         2: (16,)*7}


def wheel(d, n):
    """One opening at position d every n+6 passes, starting with the first pass."""
    if n < 0:
        raise ValueError("negative receiver size")
    return "0"*d+"1"+"0"*(span(d)*(n+6)-d-1)


def schedule(d, k, armed):
    commands = order(d, k)
    return commands if armed else QUIET[commands[1]]


def decode(op):
    return EXTRA[op] if op in EXTRA else split(op)


def step(op, phase):
    pre, post, alternate = decode(op)
    return advance(post, (ALTERNATE if alternate else ARRIVE)[advance(pre, phase)])


@dataclass(frozen=True)
class Reference:
    phases: tuple
    sent: tuple
    missed: tuple
    erased: tuple
    alarms: tuple
    tape: str


def reference(d, start, blocks, gate, errors=()):
    """Run the literal cyclic tag source and independently check all register transitions."""
    if start not in ("x", "w", "d", "e") or blocks < 1:
        raise ValueError("invalid start or number of blocks")
    if not gate or set(gate)-set("01"):
        raise ValueError("the gate needs a nonempty cycle of binary digits")
    errors = tuple(errors)
    if len(set(errors)) != len(errors) or any(k not in range(blocks) for k in errors):
        raise ValueError("each erasure needs a separate covered slot")
    pads = P*(span(d)-1)
    tape = {"x": pads+X, "w": pads+W, "d": "0"*(5*(d+1)), "e": ""}[start]
    phase = PHASE[start]
    phases, sent, missed, erased, alarms = [], [], [], [], []
    for k in range(blocks):
        armed = gate[k % len(gate)] == "1"
        if (packet(phase)[4:8] == "0110") != (not tape):
            raise AssertionError(("signal disagrees with queue", k, phase, tape))
        if not tape:
            sent.append(k)
            if not armed:
                missed.append(k)
            elif k in errors:
                erased.append(k)
            else:
                alarms.append(k*STRIDE+ANCHOR)
        if k in errors and (tape or not armed or order(d, k) != DRAIN):
            raise ValueError("erase only an emitted 0110 on an open drain contact")
        for command in TABLE:
            tape = tape[1:]+(command if tape.startswith("1") else "")
        for j, op in enumerate(schedule(d, k, armed)):
            phases.append(phase)
            # In the altered slot the first command rejoins the quiet route.
            phase = step(op, PHASE["d"] if j == 0 and k in errors else phase)
    return Reference(tuple(phases+[phase]), tuple(sent), tuple(missed), tuple(erased),
                     tuple(alarms), tape)


@lru_cache(maxsize=1)
def panel(d, blocks, gate, backend):
    """Build only from the size, length and clock. The branch and faults are separate."""
    y = pack_turn(*decode(0), "", backend)
    for k in reversed(range(blocks)):
        for op in reversed(schedule(d, k, gate[k % len(gate)] == "1")):
            y = pack_turn(*decode(op), y, backend)
    return y


@dataclass(frozen=True)
class Orbit:
    backend: str
    ticks: int
    sent: tuple
    alarms: tuple
    checks: int


def replay(d, start, blocks, gate, errors=(), *, backend="auto", right="0"):
    """Run one exact light cone with optional after-sampling toggles of cell five."""
    ref = reference(d, start, blocks, gate, errors)
    west = panel(d, blocks, gate, backend)
    row = Row(west+packet(PHASE[start]), -len(west), right=right)
    checks = [(j*PERIOD, 0, packet(i)) for j, i in enumerate(ref.phases)]
    spatial = [(j*PERIOD+ANCHOR, START, len(SPATIAL)) for j in range(7*blocks)]
    probes = [k*STRIDE+ANCHOR for k in range(blocks)]
    points = [(t, j, len(w)) for t, j, w in checks]+spatial
    points += [(t+u, SENSOR, 1) for t in probes for u in range(len(VERTICAL))]
    points += [(k*STRIDE, 4, 4) for k in range(blocks)]
    for k in ref.erased:
        checks.append((k*STRIDE+39, -18, packet(4)))
        points.append((k*STRIDE+39, -18, len(packet(4))))
    points = sorted(set(points))
    flips = [(k*STRIDE, 5) for k in ref.erased]
    actual, words = sample(row, points, backend, flips=flips)
    data = dict(zip(points, words))
    for t, j, word in checks:
        if data[t, j, len(word)] != word:
            raise AssertionError(("register", t, j, word, data[t, j, len(word)]))
    sent = tuple(k for k in range(blocks) if data[k*STRIDE, 4, 4] == "0110")
    spatial_hits = tuple(t for t, j, w in spatial if data[t, j, w] == SPATIAL)
    if (sent, spatial_hits) != (ref.sent, ref.alarms):
        raise AssertionError((sent, spatial_hits, ref.sent, ref.alarms))
    for k, t in enumerate(probes):
        armed = gate[k % len(gate)] == "1"
        pre = decode(schedule(d, k, armed)[0])[0]
        shift = 548-124*len(expand(pre))
        expected = (VERTICAL if t in ref.alarms else
                    "".join(str(stock(shift+10*j)) for j in range(len(VERTICAL))))
        seen = "".join(data[t+u, SENSOR, 1] for u in range(len(VERTICAL)))
        if seen != expected or (seen[0], seen[8]) != (str(int(not armed)), str(int(armed))):
            raise AssertionError(("sensor", k))
    return Orbit(actual, blocks*STRIDE, sent, spatial_hits, len(points))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("start", choices=("x", "w", "d", "e"))
    parser.add_argument("--size", type=int, default=0)
    parser.add_argument("--wait", type=int, default=0)
    parser.add_argument("--gate", help="explicit repeating binary availability")
    parser.add_argument("--erase", type=int, action="append", default=[])
    parser.add_argument("--blocks", type=int)
    parser.add_argument("--raw", action="store_true")
    args = parser.parse_args()
    try:
        gate = wheel(args.size, args.wait) if args.gate is None else args.gate
        blocks = len(gate)+args.size+1 if args.blocks is None else args.blocks
        ref = reference(args.size, args.start, blocks, gate, args.erase)
        print("sent", ref.sent, "closed", ref.missed, "erased", ref.erased,
              "alarms", ref.alarms)
        if args.raw:
            print(replay(args.size, args.start, blocks, gate, args.erase))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
