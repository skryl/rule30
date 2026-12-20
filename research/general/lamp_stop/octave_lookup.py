"""Replay a fixed tape of nested signed lookups under ordinary Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.lamp_stop.octave import cap
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow import hidden_tile_follow_unary as unary


@dataclass(frozen=True)
class Stage:
    data: str
    table: str

    def __post_init__(self):
        if len(binary(self.table)) != 2*len(binary(self.data))+1:
            raise ValueError("data of length n needs 2n+1 table bits")

    def address(self, sign):
        return len(self.data)+(1-2*sign)*self.data.count("1")


def pitch(stages):
    n = 1
    for s in reversed(stages):
        n = 2+(184*len(s.data)+1)*n
    return n


def distance(s, tail):
    return 3094*(92*len(s.data)*pitch(tail)+1)


def stations(stages):
    return sum(distance(s, stages[k+1:]) for k, s in enumerate(stages))


def gate(label):
    return f"..{label}H"


def weights(s, n):
    return "".join((".N.N" if bit == "1" else ".H.H")*(91*n) for bit in s.data)


def program(stages):
    """Compile every entry independently of the launch and all selected indices."""
    if not stages:
        return ""
    s, *tail = stages
    child = program(tail)
    reverse = weights(tail[0], pitch(tail[1:])) if tail else ""
    entries = []
    for label in s.table:
        repair = gate(1-int(label))+reverse if tail else ""
        entries.append(gate(label)+child+repair)
    return weights(s, pitch(tail))+"".join(entries)


@cache
def read(p):
    return f"{phase.layers(1)[p]:01194b}"


@cache
def panel(op, p):
    return f"{unary.fields(op)[p]:03789b}"


def install(sign, stages):
    """Use a direct Octave launch (zero preceding slots) and a period-40596 west."""
    if sign not in (0, 1):
        raise ValueError("expected zero or one")
    p = 4
    data = []
    for op in ".."+program(stages):
        data.append(read(p))
        p = (p+13) % 34
        if op != ".":
            data.append(panel(op, p))
            p = (p+19) % 34
    tail = "".join(read((p+13*k) % 34) for k in range(34))
    body = "".join(data)[::-1]
    return Row(body+f"{cap(1-sign):0305b}"[::-1], 773+stations(stages)-len(body), tail)


@dataclass(frozen=True)
class Contact:
    tick: int
    site: int
    bit: int


def schedule(sign, stages, flip=None):
    tick, site = 2290, stations(stages)
    yield Contact(tick, site, sign)
    for k, s in enumerate(stages):
        if k == flip:
            sign ^= 1
        a = s.address(sign)
        tail = stages[k+1:]
        dx = distance(s, tail)
        tick += 12354*(pitch(tail)*(91*len(s.data)+a)+1)-dx
        site -= dx
        sign = int(s.table[a])
        yield Contact(tick, site, sign)


def horizon(stages):
    """Completion bound independent of the data, table and launch."""
    total = 2290
    for k, s in enumerate(stages):
        tail = stages[k+1:]
        total += 12354*(93*len(s.data)*pitch(tail)+1)-distance(s, tail)
    return total


def replay(sign, stages, *, flip=None, scan=False, backend="auto"):
    if flip is not None and not 0 <= flip < len(stages):
        raise ValueError("flip selects a sign before a stage, numbered from zero")
    if backend == "auto" and not EXE.is_file():
        raise ValueError("make orbit_fast first")
    row = install(sign, stages)
    path = tuple(schedule(sign, stages, flip))
    edit = (path[flip].tick, path[flip].site) if flip is not None else None
    engine, readings = sample(row, [(p.tick, p.site, 17) for p in path], backend, flip=edit)
    if readings != [MARKS[p.bit] for p in path]:
        raise AssertionError((readings, path))
    if scan:
        hits = []
        for bit, word in enumerate(MARKS):
            _, t = first(row, word, horizon(stages), engine, site=0, flip=edit)
            if t is not None:
                hits.append((t, bit))
        if not hits or min(hits) != (path[-1].tick, path[-1].bit):
            raise AssertionError((hits, path))
    return engine, path


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sign", choices=(0, 1), type=int)
    parser.add_argument("stage", nargs="+", help="DATA:TABLE, for example 1:100")
    parser.add_argument("--flip", type=int, help="edit just before this zero-indexed stage")
    parser.add_argument("--scan", action="store_true", help="also check the first mark at site zero")
    args = parser.parse_args()
    plan = tuple(Stage(*term.split(":")) for term in args.stage)
    print(replay(args.sign, plan, flip=args.flip, scan=args.scan))
