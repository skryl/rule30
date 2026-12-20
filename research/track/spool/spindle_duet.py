"""Independent two-letter junctions feeding a full eight-rule command."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b
from research.track.spool import spindle_reel as r
from research.track.spool import spindle_rank as rank

CLOCK = (30, 18, 0x17317BF)
GATE = ((12, 9, 0x55F), (8, 6, 0x66))


def byte(bit):
    return f"{s.MARK[int(bit)]:08b}"[::-1]


@cache
def repeating_stock():
    """Split the repeated 18-tick oscillator stock into stem and cycle.

    Return both strings nearest to farthest from the two operands.
    The finite-state recurrence in DuetPeriodic is independent of them.
    """
    width, ticks, code = CLOCK
    seen, out = {}, []
    mask = (1 << (2*ticks))-1
    while code not in seen:
        seen[code] = len(out)
        digit = (code >> (width-1)) & 1
        out.append(str(digit))
        bit = digit ^ (s.advance(code << 1, ticks) & 1)
        code = ((code << 1) | bit) & mask
    n = seen[code]
    return "".join(out[:n]), "".join(out[n:])


def endless(a, d):
    """An actual ultimately periodic background for the two-letter clock."""
    stem, cycle = repeating_stock()
    return Row(stem[::-1]+byte(a)+byte(d), -len(stem), cycle)


def parts(payload, n, k, i, plan):
    """Build the program for an ordinal without seeing either operand."""
    yield from (CLOCK,)*k
    yield from GATE
    yield from b.parts(payload, n, i)
    if plan is not None:
        for c, emit, keep in plan(payload, n, i, None):
            yield from r.operation(c, not i % (1 << n), emit, keep)


def layout(west, east, payload, k, widths=None):
    """Return a literal physical row and its continuation budget.

    The optional second command uses only frame widths. As in Rank,
    interpreting that second command assumes a matching one-hot domain.
    """
    if (not binary(west) or not binary(east) or len(west) != len(east)
            or set(payload)-{"0", "1"} or k < 0):
        raise ValueError("use two equally long nonempty binary operands, a binary payload and k≥0")
    n = s.depth(len(west))
    size, slots = None, []
    pilots = (1 << (n-1))+1
    plan = None if widths is None else rank.plan(widths)
    for i, (a, d) in enumerate(zip(west+"1"*pilots, east+str(1-k % 2)*pilots)):
        strip = b.compile_parts(tuple(parts(payload, n, k, i, plan)))
        extra, rest = divmod(len(strip)-30*k-20-b.span(payload, n), 39)
        if rest or size is not None and extra != size:
            raise ValueError("nonuniform continuation")
        size = extra
        side = b.span(payload, n)+39*(extra+k+1)-8
        slots.append(strip.rjust(side, "0")+byte(a)+byte(d))
    return Row("".join(slots), 30*k+28), size


def initial(payload, n, k, size, i):
    return b.origin(payload, n, i)+39*(size+k+1)*(i+1)+30*k+20


def marker(payload, n, k, size, i):
    return 18*k+3, initial(payload, n, k, size, i)-12*k+11


def windows(payload, n, k, size, count):
    for j in range(k+1):
        for i in range(count):
            yield 18*j, initial(payload, n, k, size, i)-12*j, 16
    for i in range(count):
        yield (*marker(payload, n, k, size, i), 1)
    elapsed = 18*k+15
    pitch = b.span(payload, n)+8+39*size
    for t, site, width in r.windows(payload, n, count, size):
        i = (site-t)//pitch
        yield elapsed+t, site+39*(k+1)*(i+1)+elapsed, width


def replay(west, east, payload, k, backend="auto", *, edit=None, widths=None):
    """Return the engine, pair bytes over time, pre-edit markers and full epoch samples."""
    row, size = layout(west, east, payload, k, widths)
    count, n = len(west), s.depth(len(west))
    if edit is not None and not 0 <= edit < count:
        raise ValueError("edit one real operand")
    change = None if edit is None else marker(payload, n, k, size, edit)
    engine, raw = sample(row, windows(payload, n, k, size, count), backend, flip=change)
    cut = (k+1)*count
    clocks = [raw[j:j+count] for j in range(0, cut, count)]
    bits = "".join(raw[cut:cut+count])
    rows = [raw[j:j+count+1] for j in range(cut+count, len(raw), count+1)]
    return engine, clocks, bits, rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("west", help="west operands in lane order")
    parser.add_argument("east", help="east operands in lane order")
    parser.add_argument("payload", help="binary payload of rule 5")
    parser.add_argument("k", type=int, help="number of clock operations")
    parser.add_argument("--edit", type=int, help="flip a generated east marker at the given lane")
    args = parser.parse_args()
    engine, clocks, bits, rows = replay(
        args.west, args.east, args.payload, args.k, edit=args.edit)
    print(engine)
    for j, stage in enumerate(clocks):
        print("clock", j, " ".join(slot[6]+slot[14] for slot in stage))
    print("east markers before intervention", bits)
    for j, (phase, tape) in enumerate(b.epochs(s.depth(len(args.west)), rows)):
        print(j, "Y" if j % 2 else "X", "phase", phase, tape)
