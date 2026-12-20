"""A one-cell address request fetches a stored bit and its attached unary instruction."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_delay_jump as jump
from research.general.orbits.orbits import cone, first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_pair_bridge as bridge
from research.hidden_tile.follow.hidden_tile_follow_phase import tick


def pin(k):
    return 16370+28470*k


def space(bits):
    return ("0"*72).join(binary(bits))


def install(f, g, data, ops):
    if len(binary(data)) != len(ops):
        raise ValueError("supply one instruction per literal")
    entries = {5+10*i: bit+op for i, (bit, op) in enumerate(zip(data, ops, strict=True))}
    program, left = jump._tape(entries)
    read = f"{jump.phase.layers(1)[18]:01194b}"[::-1]
    western = program+read+jump._place("0"*15+"100", 22)
    return bridge.install(space(f), space(g), site=15423, western=western, left=left)


def prepare(row):
    """Two ordinary ticks on the finite patch and both exact periodic tails."""
    start, end = row.start-2, row.start+len(row.data)+2
    west, east = len(row.left), len(row.right)
    bits = cone(row, start-west-2, end+east+2)
    width = len(bits)-4
    word = tick(tick(int(bits[::-1], 2))) % (1 << width)
    values = f"{word:0{width}b}"[::-1]
    return Row(values[west:-east], start, values[:west][::-1], values[-east:])


def select(row, k):
    j = pin(k)-row.start
    if k < 0 or not 0 <= j < len(row.data):
        raise ValueError("address outside the installed slots")
    return Row(row.data[:j]+"1"+row.data[j+1:], row.start, row.left, row.right)


@dataclass(frozen=True)
class Report:
    engine: str
    through: int
    first_tick: int | None
    word: str | None
    readings: tuple[str, ...]


def replay(f, g, data, ops, *, request=None, wait=0, count=1, backend="auto", flip=False):
    if count < 0:
        raise ValueError("nonnegative read count required")
    x = prepare(install(f, g, data, ops))
    changes = []
    if wait:
        if wait < 0 or request is None or "1" in f or not 0 <= request < len(f):
            raise ValueError("a delayed request needs one installed pin on an idle board")
        # The dormant, translated pin is known low. Its single diagnostic
        # flip is therefore exactly a high assignment.
        changes.append((24820*wait, pin(request)+24820*wait))
    elif request is not None:
        x = select(x, request)
    through = 50328+99660*(max(0, len(g)-1)+wait)
    events = []
    for word in jump.MARKS:
        engine, t = first(x, word, through, backend, site=-175, flips=changes)
        if t is not None:
            events.append((t, word))
    if not events:
        return Report(engine, through, None, None, ())
    start, word = min(events)
    readings = ()
    if count:
        windows = [(start+74840*i+3742*j, -175-24820*i-1241*j, 1)
                   for i in range(count) for j in (0, 1)]
        _, bits = sample(x, windows, engine, flips=changes, flip=(start, -175) if flip else None)
        readings = tuple(bits[i]+bits[i+1] for i in range(0, len(bits), 2))
    return Report(engine, through, start, word, readings)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("f", help="initial request bits")
    parser.add_argument("g", help="stored enables")
    parser.add_argument("data", help="literal bits")
    parser.add_argument("ops", help="unary instructions, one per literal")
    parser.add_argument("--request", type=int)
    parser.add_argument("--wait", type=int, default=0, help="delay the request by this many 24820-tick periods")
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    print(replay(args.f, args.g, args.data, args.ops, request=args.request, wait=args.wait,
                 count=args.count, flip=args.flip))
