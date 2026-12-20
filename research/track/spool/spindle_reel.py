"""Read the generated high-phase tape into the next command in one Rule 30 orbit."""

from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b


def operation(c, live, emit, keep):
    """Serial operation. An inactive physical lane still has a valid stock."""
    if not live:
        return b.high(c, False, False)
    if not emit:
        return (14, 7, 0x14D3), (13, 10, 7542), (12, 7, 0x1B1)
    sender, gate, recovery = b.high(c, True, keep)
    return ((14, 7, 0x8FF) if c is None else sender), gate, recovery


def enabled(i, n):
    return not i % (1 << n) and bool((i >> n) & 1)


def echo(payload, n, i, mask):
    for r, c in enumerate([None, *map(int, payload)]):
        yield c, enabled(i, n), mask(i, r)


def open_mask(i, r):
    return True


def layout(word, payload, plan=echo, mask=open_mask):
    if not binary(word) or set(payload)-{"0", "1"}:
        raise ValueError("supply a nonempty binary word and a binary program")
    n = s.depth(len(word))
    stock, size = [], None
    for i, a in enumerate(word+"0"*((1 << (n-1))+1)):
        program = list(b.parts(payload, n, i))
        extra = list(plan(payload, n, i, mask))
        if size is None:
            size = len(extra)
        if size != len(extra):
            raise ValueError("use equal continuation lengths on every lane")
        for c, emit, keep in extra:
            program.extend(operation(c, not i % (1 << n), emit, keep))
        strip = b.compile_parts(tuple(program))
        stock.append(strip+f"{s.MARK[int(a)]:08b}"[::-1])
    return Row("".join(stock), 0), size


def windows(payload, n, count, size):
    """Identical low and high windows to Burst, with a wider pitch and more dates."""
    span = b.span(payload, n)
    for t, j, width in b.windows(payload, n, count):
        # The trajectory starts at the X byte and moves west. In the moving
        # frame its westernmost observed cell never leaves that original lane.
        i = (j-t)//(span+8)
        yield t, j+39*size*(i+1), width
    for r in range(len(payload)+1, len(payload)+1+size):
        t, d = 14*n+24*r, 10*n+15*r
        for age, delta, width in ((7, 7, 12), (17, 10, 8)):
            for i in range(count+1):
                j = b.origin(payload, n, i)+39*size*(i+1)
                yield t+age, j-d-delta, width


def intervention(payload, n, count, size, i, r):
    if not 0 <= i < count or not enabled(i, n):
        raise ValueError("edit an accepted data lane")
    if not 0 <= r < len(payload) or payload[r] != "1":
        raise ValueError("edit a one position of the program")
    j = b.origin(payload, n, i)+39*size*(i+1)
    return 14*n+24*(r+1)+17, j-10*n-15*(r+1)-10+6


def replay(word, payload, backend="auto", *, edit=None, plan=echo, mask=open_mask):
    if not EXE.is_file() and backend != "python":
        raise RuntimeError("build orbit_fast for full replay")
    row, size = layout(word, payload, plan, mask)
    count, n = len(word), s.depth(len(word))
    trial = None if edit is None else intervention(payload, n, count, size, *edit)
    engine, raw = sample(row, windows(payload, n, count, size), backend, flip=trial)
    return engine, [raw[i:i+count+1] for i in range(0, len(raw), count+1)]


def read(rows, tag):
    """Read one continuation output in lane-major order, omitting empty slots."""
    return "".join(slot[::-1] for lane in zip(*[r[:-1] for r in rows])
                   for slot in lane if slot[tag] != slot[tag+1])


def epochs(payload, n, rows):
    """The final write follows a phase-zero Z return on the controller domain."""
    cut = 2*n+1+2*(len(payload)+1)
    previous = list(b.epochs(n, rows[:cut]))
    if previous[-1][0] != 0:
        raise ValueError("the command must finish in phase zero")
    yield from previous
    yield previous[-1][0], read(rows[cut::2], 8)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="nonempty binary word with odd part of its length 1 mod 4")
    parser.add_argument("payload", help="binary payload in rule 5")
    parser.add_argument("--edit", type=int, nargs=2, metavar=("LANE", "PAYLOAD_INDEX"))
    args = parser.parse_args()
    engine, rows = replay(args.word, args.payload, edit=args.edit)
    print(engine, "width", len(layout(args.word, args.payload)[0].data))
    for stage, (phase, tape) in enumerate(epochs(args.payload, s.depth(len(args.word)), rows)):
        print(stage, "Y" if stage % 2 else "X", "phase", phase, tape)
