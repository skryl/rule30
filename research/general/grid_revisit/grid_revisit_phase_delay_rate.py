"""A two-speed period-17 tape selects a literal and an attached instruction."""

from argparse import ArgumentParser
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_delay_jump as jump
from research.general.grid_revisit import grid_revisit_phase_delay_read as read
from research.general.grid_revisit.grid_revisit_phase_delay_rate_proof import FAST, SLOW
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_pair as pair
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge_proof import layers
from research.hidden_tile.overview.hidden_tile import WORDS


def pin(k):
    return 16370+90958*k


def plate(w):
    if w not in (0, 1):
        raise ValueError("a rate bit must be zero or one")
    return (WORDS[0]*3+f"{SLOW:0350b}"[::-1]) if w else f"{FAST:0428b}"[::-1]


@cache
def slot(a, b, w):
    return pair.slot(a, b)+plate(w)*2


def install(f, g, w, entries):
    """Place three independent tracks beside the table, without computing an address."""
    if len(binary(f)) != len(binary(g)) or len(binary(g)) != len(binary(w)):
        raise ValueError("one request, enable and weight per logical slot")
    program, left = jump._tape(entries)
    western = program+f"{jump.phase.layers(1)[18]:01194b}"[::-1]+jump._place("0"*15+"100", 22)
    converter = f"{layers()[17]:0764b}"[::-1]
    bank = "".join(slot(int(a), int(b), int(c))+slot(0, 0, int(c))*72
                   for a, b, c in zip(f, g, w, strict=True))
    return Row(western+converter+bank, -1194-len(program), left, slot(0, 0, 0))


def select(x, k):
    i = pin(k)-x.start
    if k < 0 or i >= len(x.data):
        raise ValueError("request outside the installed slots")
    return Row(x.data[:i]+"1"+x.data[i+1:], x.start, x.left, x.right)


def replay(f, g, w, entries, *, request=None, count=1, backend="auto", flip=False):
    """Locate the first stationary report by scanning both words on raw cells."""
    if count < 0:
        raise ValueError("nonnegative read count required")
    x = read.prepare(install(f, g, w, entries))
    if request is not None:
        x = select(x, request)
    through = 498+9966*(5+32*max(0, len(f)-1))
    events = []
    for word in jump.MARKS:
        engine, t = first(x, word, through, backend, site=-175)
        if t is not None:
            events.append((t, word))
    if not events:
        return read.Report(engine, through, None, None, ())
    start, word = min(events)
    readings = ()
    if count:
        windows = [(start+3742*i, -175-1241*i, 1) for i in range(2*count)]
        _, bits = sample(x, windows, engine, flip=(start, -175) if flip else None)
        readings = tuple(bits[i]+bits[i+1] for i in range(0, len(bits), 2))
    return read.Report(engine, through, start, word, readings)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("f", help="request bits, first slot first")
    parser.add_argument("g", help="enables")
    parser.add_argument("w", help="weight bits")
    parser.add_argument("--entry", action="append", nargs=2, metavar=("ADDRESS", "BIT_OP"),
                        default=[], help="e.g. --entry 36 1N")
    parser.add_argument("--request", type=int, help="set a single prepared pin high")
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--flip", action="store_true", help="diagnostic edit after the first report")
    args = parser.parse_args()
    memory = {int(i): v for i, v in args.entry}
    print(replay(args.f, args.g, args.w, memory, request=args.request, count=args.count, flip=args.flip))
