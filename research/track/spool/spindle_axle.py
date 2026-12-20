"""Eight-phase high command to a stationary four-tick Rule 30 detector."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as burst
from research.track.spool import spindle_reel as reel
from research.track.spool.spindle_watch_fifo_tap import selected

ADAPTER = (30, 16, 0xE3C2047)
MERGE = 0x7101C40710FC7101C43F1C40710FC7101C43F1C40710FC710FC7101C40710FC710FC710FC710FC710
PAD = 0xFC710
IDLE = tuple(s.advance(0xFC710FC710FC710, t) & 0xFFFFF for t in range(12))


class Board(NamedTuple):
    row: Row
    lane: int
    mark: tuple[int, int]
    origin: int
    time: int
    port: int
    cutoff: int
    depth: int
    span: int
    size: int


class Trace(NamedTuple):
    mark: tuple[int, int]
    before: str
    epochs: list
    launch: int
    trit: int
    cutoff: int
    history: str

    @property
    def reports(self):
        return "0100" in self.history


def clock(t):
    """The idle detector at physical site zero."""
    return str(IDLE[t % 12] >> ((7-t) % 20) & 1)


@lru_cache(maxsize=4)
def cap(r):
    """Invert a fixed alternating half-line, using only the idle clock.

    Sites -r and 1-r move in the +1 frame. Their columns supply all
    eastern pairs until r. Inverting each successive column takes
    log2(r) packed suffix XORs. Below -4r the initial row alternates.
    """
    def column(j):
        word = sum((v >> ((7+j) % 20) & 1) << t for t, v in enumerate(IDLE))
        return (word * (((1 << (12*((r+11)//12)))-1) // 4095)) & mask

    mask = (1 << r)-1
    a, b = column(-r), column(1-r)
    data = bytearray(3*r)
    for k in range(3*r):
        x = (a | b) | ((k & 1) << r)
        d = 1
        while d <= r:
            x ^= x >> d
            d *= 2
        data[-1-k] = 48+(x & 1)
        a, b = x & mask, a
    return data.decode("ascii")


def layout(word, payload, ordinal=0, pos=0, margin=0, mask=reel.open_mask, *, capped=True):
    """Construct both periodic tails and the complete finite patch.

    Neither the precomputed command stock nor the receiver checks
    word[lane]. Its only initial occurrence is in the selected X byte.
    """
    if not binary(word) or not binary(payload) or min(ordinal, margin) < 0:
        raise ValueError("give nonempty words and nonnegative ordinal and margin")
    depth = s.depth(len(word))
    if (len(word) >> (depth-1)) % 4 != 1:
        raise ValueError("the odd part of the input length must be 1 mod 4")
    lane = selected(depth, ordinal)
    if lane >= len(word):
        raise ValueError("select an existing compressed symbol")
    east, size = reel.layout(word[:lane]+"0"+word[lane+1:], payload, mask=mask)
    t, p = reel.intervention(payload, depth, len(word), size, lane, pos)
    span = burst.span(payload, depth)+39*size
    parts = list(burst.parts(payload, depth, lane))
    for c, emit, keep in reel.echo(payload, depth, lane, mask):
        parts.extend(reel.operation(c, True, emit, keep))
    balance = (4-depth) % 12
    parts.extend([(24, 14, s.STOCK["keep"])]*balance)
    parts.append(ADAPTER)
    T = sum(k for _, k, _ in parts)+216
    edge = -8-sum(w for w, _, _ in parts)-326
    point = 7-40*(T+margin)
    r = T+12*(123*(T//24)+5*margin-1)+10
    # At launch the entire west is 20-periodic. Pulling it back is
    # exact using this many cells, by Axle.Background.restore.
    width = 20*((22*T+19)//20)
    stock = (MERGE << width) | (PAD * (((1 << width)-1) // 0xFFFFF))
    west = burst.compile_parts((*parts, (width+326, 0, stock)))
    origin = edge+point
    mark = t, p-(span+8)*(lane+1)-origin
    drive = f"{s.MARK[int(word[lane])]:08b}"[::-1]
    base = Row(west+drive+east.data, -width-point, f"{PAD:020b}")
    if capped:
        base = Row(cap(r)+cone(base, -r, base.start+len(base.data)), -4*r, "01")
    return Board(base, lane, mark, origin, T, -point+T, r, depth, span, size)


def replay(word, payload, backend="auto", *, ordinal=0, pos=0, margin=0, beyond=100,
           edit=False, mask=reel.open_mask):
    """Sample the actual program and every detector tick on one orbit."""
    if beyond < 0:
        raise ValueError("negative verification window")
    b = layout(word, payload, ordinal, pos, margin, mask)
    moved = (b.span+8)*(b.lane+1)
    windows = []
    for t, p, width in reel.windows(payload, b.depth, len(word), b.size):
        lane = (p-t)//(b.span+8)
        windows.append((t, p-b.origin-(moved if lane == b.lane else 0), width))
    cut = len(windows)
    windows.append((b.time, b.port, 16))
    windows.extend((t, 0, 1) for t in range(b.cutoff+beyond+1))
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, data = sample(b.row, (windows[i] for i in order), backend, flip=b.mark if edit else None)
    raw = [None]*len(data)
    for i, v in zip(order, data, strict=True):
        raw[i] = v
    stages = [raw[i:i+len(word)+1] for i in range(0, cut, len(word)+1)]
    bit = stages[2*b.depth+2+2*(pos+1)][b.lane][6]
    return engine, Trace(b.mark, bit, list(reel.epochs(payload, b.depth, stages)), b.time,
                         int(raw[cut][::-1], 2), b.cutoff, "".join(raw[cut+1:]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--margin", type=int, default=0)
    parser.add_argument("--beyond", type=int, default=100)
    parser.add_argument("--edit", action="store_true")
    args = parser.parse_args()
    engine, trace = replay(**vars(args))
    for i, (phase, tape) in enumerate(trace.epochs):
        print(f"epoch {i} phase {phase}  {tape}")
    print(engine, "generated", trace.before, "at", trace.mark, "edited", args.edit)
    print("launch", trace.launch, hex(trace.trit), "cutoff", trace.cutoff)
    print("site 0 around cutoff", trace.history[trace.cutoff-15:trace.cutoff+8])
    print("first 0100 ending", trace.history.index("0100")+3 if trace.reports else "none observed")
