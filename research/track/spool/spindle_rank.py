"""Two variable-length eight-rule commands with one-hot frame geometry."""

from argparse import ArgumentParser

from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b
from research.track.spool import spindle_reel as r


def guide(widths):
    """For each selected slot, its mandatory-zero offset and whether it has a zero."""
    start = 0
    out = []
    for width in widths:
        if width < 0:
            raise ValueError("frame widths must be nonnegative")
        out.extend((start+j, j < width) for j in range(width+1))
        start += width
    return out


def input_word(widths, marks, n=1, fill="0"):
    """A convenient test source with the marked short frames at selected ordinals."""
    if n < 1 or fill not in ("0", "1") or len(widths) != len(marks):
        raise ValueError("supply one mark per frame and a positive first depth")
    count = sum(a+1 for a in widths)
    word = [fill]*((4*count+1) << (n-1))
    j = 0
    for width, mark in zip(widths, marks):
        if not 0 <= mark <= width:
            raise ValueError("mark outside frame")
        for pos in range(width+1):
            word[(2*j+1) << n] = str(int(pos == mark))
            j += 1
    return "".join(word)


def check(payload, widths, word):
    """Check the source domain separately from compiling the mask."""
    n = s.depth(len(word))
    t = s.depth(sum(widths))
    if (sum(widths) >> (t-1)) % 4 != 1 or len(payload) % (2 << t):
        raise ValueError("second command requires aligned payload and frame widths")
    if len(word) != (4*len(guide(widths))+1) << (n-1):
        raise ValueError("first width disagrees with template")
    short = word[1 << n::2 << n]
    for width in widths:
        if short[:width+1].count("1") != 1:
            raise ValueError("expected one high per selected frame")
        short = short[width+1:]
    return n, t


def tickets(payload, n, i, template):
    """Each ticket is (nominal ordinal, emission, valid)."""
    j = i >> (n+1)
    if not r.enabled(i, n):
        return [(0, None, False)]*(len(payload)+2)
    if j >= len(template):
        # The final pilot can be an accepted ordinal. Lean treats out-of-range
        # template flags as false and retains its conditional payload section.
        start, pad = sum(flag for _, flag in template), False
    else:
        start, pad = template[j]
    items = [(start+d, int(bit), True) for d, bit in enumerate(payload)]
    return items+[(start, None, pad), (start, 0, pad)]


def plan(widths):
    """The compiler only receives frame widths, program bits and lane geometry."""
    template = guide(widths)
    t = s.depth(sum(widths))

    def program(payload, n, i, unused):
        labels = tickets(payload, n, i, template)
        for k in range(t):
            for rank, c, valid in labels:
                yield c, valid and rank % (1 << k) == 0, rank % (2 << k) == 0
        for rank, c, valid in labels:
            live = valid and rank % (1 << t) == 0
            keep = live and (rank >> t) % 2 == 1
            if live and c == 1:
                yield None, False, keep
                for bit in payload:
                    yield int(bit), True, keep
            else:
                yield c, live, keep
                for _ in payload:
                    yield None, False, keep
            yield c, live, False

    return program


def replay(word, payload, widths, backend="auto", *, edit=None):
    check(payload, widths, word)
    return r.replay(word, payload, backend, edit=edit, plan=plan(widths))


def epochs(payload, n, t, rows):
    """Return all observed tape/phase pairs in cyclic-tag order."""
    cut = 2*n+1+2*(len(payload)+1)
    previous = list(b.epochs(n, rows[:cut]))
    yield from previous
    low, high = previous[-1][0], previous[2*n][0]
    size = len(payload)+2
    for k in range(t):
        block = rows[cut:cut+2*size]
        cut += 2*size
        yield low, r.read(block[::2], 8)
        yield high if k+1 == t else low, r.read(block[1::2], 6)
    block = rows[cut:]
    if len(block) != 2*size*size:
        raise ValueError("incomplete high readout")
    lines = []
    for lane in zip(*[stage[:-1] for stage in block[::2]]):
        for i, cell in enumerate(lane):
            if cell[8] != cell[9]:
                lines.append((cell[:4] if (i+1) % size == 0 else cell[4:12])[::-1])
    yield high, "".join(lines)
    yield low, r.read(block[1::2], 6)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", help="binary word in rule 5")
    parser.add_argument("frames", nargs="+", help="width,mark pairs with zero-based mark")
    parser.add_argument("--depth", type=int, default=1, help="first thinning depth")
    parser.add_argument("--edit", type=int, nargs=2, metavar=("LANE", "PAYLOAD_INDEX"))
    args = parser.parse_args()
    widths, marks = zip(*(map(int, q.split(",")) for q in args.frames))
    word = input_word(widths, marks, args.depth)
    n, t = check(args.payload, widths, word)
    engine, rows = replay(word, args.payload, widths, edit=args.edit)
    row, _ = r.layout(word, args.payload, plan(widths))
    print(engine, "width", len(row.data), "input", word)
    for stage, (phase, tape) in enumerate(epochs(args.payload, n, t, rows)):
        print(stage, "Y" if stage % 2 else "X", "phase", phase, tape)
