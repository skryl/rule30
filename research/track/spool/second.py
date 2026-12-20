"""Plain period-five board, dependent sweeps and a five-state transfer.

The 24 inverse scans describe an earlier physical row at a prefix return.
The replay never computes an input count or the source walker to choose
slots. Literal mode scans every site in the finite prefix. Fast mode first
checks exactly that each repeated stock panel leaves the scan unchanged.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.ring_scan.ring_scan import scan, text
from research.track.spool.track_spool import X, Y, epoch

STOCK = (1, 1, 1, 0, 0)*4
SWITCH = (22, 26, 31, 37, 46, 47, 66, 67)


def start():
    # The incoming pair from the undisturbed eastern period-five exterior.
    def carry(k):
        j = (4-2*k) % 5
        return 2 if j < 3 else int(j == 3)

    return tuple(carry(i) for i in range(1, 25))


def transfer(state, word):
    """One column state per inverse row, least inverse depth first."""
    out = []
    for c in state:
        word, v = scan(word, c)
        out.append(v)
    return tuple(out), word


@dataclass(frozen=True)
class Lane:
    west: tuple
    core: tuple
    east: tuple


@lru_cache(None)
def compact_lane(state, bit):
    s, before = transfer(state, STOCK)
    if s != state:
        raise AssertionError("Incoming stock does not repeat")
    s, core = transfer(s, (1, 1, bit, 0, 0) + (1, 1, 1, 0, 0)*19)
    q, after = transfer(s, STOCK)
    if q != s:
        raise AssertionError("Outgoing stock does not repeat")
    return s, Lane(after, core, before)


def panels(bits, r=1, literal=False):
    """r repeats of each twenty-site panel. The ribbon runs east to west."""
    if not bits or any(b not in "01" for b in bits) or r < 1:
        raise ValueError("Expected a nonempty bit string and positive panel count")
    state = start()
    rows = []
    for bit in map(int, bits):
        if literal:
            stock = STOCK*r
            data = stock + (1, 1, bit, 0, 0) + (1, 1, 1, 0, 0)*19 + stock
            state, row = transfer(state, data)
            if row[:20*r] != row[:20]*r or row[-20*r:] != row[-20:]*r:
                raise AssertionError("Irregular stock")
            current = Lane(row[-20:], row[20*r:20*r+100], row[:20])
        else:
            state, current = compact_lane(state, bit)
        rows.append(current)
    return rows


def wiring(symbol, phase, y):
    """The three fixed wiring templates. A cursor chooses the Y template."""
    if not y:
        return "".join(X[i] for i in symbol)
    zero = Y[0] + "0000"
    one = ((Y[0]+Y[1])*2 if phase else Y[1]) + "0000"
    return "".join(one if i else zero for i in symbol)


def output(lane, count, symbol, phase, y, rail):
    template = wiring(symbol, phase, y)
    pad = lane.east[1]
    words = []
    for i in range(count):
        slot = "".join(str(rail(i) if v == "1" else pad) for v in template)
        if "1" in slot:
            words.append(slot)
    return "".join(words)


def second_lane(lane, n, later, p, q, y, side):
    """Four rails for up to two colds. side selects the middle rail source."""
    if side == "local":
        side = "before" if lane.east[8] else "after"
    middle = {"before": lambda _: lane.east[6],
              "after": lambda _: lane.west[6],
              "transient": lambda i: lane.core[SWITCH[i]]}[side]
    records = [
        ((4 if later and p else 2)*n, (0, 1) if not later or p else (0,),
         lambda _: lane.west[8]),
        (n//2 if later else n, (0,), middle),
        (2*n, (0,) if later else (0, 1), lambda _: lane.east[16]),
        (int(not later), (0,), lambda _: lane.core[21]),
    ]
    return "".join(output(lane, count, unit, q, y, rail) for count, unit, rail in records)


def five_lane(lane, n, later, p, q, y):
    """Five physical cases, in the same order as Five.fieldAt."""
    before, after = lane.east, lane.west
    outer = after[14] if before[14] else before[15]
    odd = after[7] if before[7] else before[7]
    inner = after[10] if before[16] else before[16]
    records = [
        ((4 if later and p else 2)*n, (0, 1) if not later or p else (0,), outer),
        (n//2 if later else n, (0,), odd),
        (2*n, (int(not p),) if later else (0, 1), inner),
        (int(not later or not p), (0,), lane.core[21]),
        (int(not later or p), (0,), lane.core[41]),
    ]
    return "".join(output(lane, count, unit, q, y, lambda _: bit)
                   for count, unit, bit in records)


def third_lane(lane, n, p, q, f, y):
    before, after = lane.east, lane.west
    fresh = before[14]
    outer = after[14] if fresh else before[15]
    odd = after[7] if before[7] else before[7]
    inner = after[10] if before[16] else before[16]
    records = [
        ((8 if q and fresh else 4)*n if p else n,
         (0, 1) if p and q and fresh else (0,), outer),
        (n//4, (0,), odd),
        ((2 if not p and q else 1)*n, (0, 1) if not p and q else (0,), inner),
    ]
    return "".join(output(lane, count, unit, f, y, lambda _: bit)
                   for count, unit, bit in records)


def fourth_lane(lane, n, p, q, f, y):
    before, after = lane.east, lane.west
    outer = after[14] if before[14] else before[15]
    odd = after[7] if before[7] else before[7]
    inner = after[10] if before[16] else before[16]
    weights = (((8 if q and before[14] else 2)*n if p else n//2, outer),
               (n//8, odd), (2*n if not p and q else n//2, inner))
    # Each slot uses another copy of the same certified 20-site panel.
    return "".join(output(lane, 1, (0, 1) if f else (0,), f, y, lambda _: bit)
                   * (16*n if f else count) for count, bit in weights)


def observe(rows, d, later, y, mode="five", cut=None):
    n = 1 << (2*d+1)
    end = rows[-1].west
    p = 1-end[7] if mode == "five" else end[5]
    q = end[8] if later else p
    if mode == "five" and later in (2, 3):
        f = end[14]
        emit = third_lane if later == 2 else fourth_lane
        return "".join(emit(row, n, p, q, f, y) for row in rows), 4*f
    if mode == "five":
        tape = "".join(five_lane(row, n, later, p, q, y) for row in rows)
    else:
        def side(i):
            if mode == "window":
                return "before" if i < cut else "after"
            return mode
        tape = "".join(second_lane(row, n, later, p, q, y, side(i))
                       for i, row in enumerate(rows))
    return tape, 4*q


def source(bits, d):
    return "".join((X[0]+X[int(b)])*(1 << d) for b in bits), 4


def trial(bits, d=1, mode="five", cut=None, literal=False):
    """Check late readouts against direct cyclic-tag commands."""
    more = mode == "five" and d > 0
    r = (3840 if more else 960 if mode == "five" else 768) << (2*d+1)
    rows = panels(bits, r, literal)
    expected = source(bits, d)
    for i in range(2*d+8+4*more):
        if i >= 2*d+4:
            t = i-(2*d+4)
            observed = observe(rows, d, t//2, t%2, mode, cut)
            if expected != observed:
                raise AssertionError((bits, d, i, mode, len(expected[0]), len(observed[0])))
            yield i, observed[1], observed[0]
        expected = epoch(*expected)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("d", type=int, choices=range(5))
    parser.add_argument("--literal", action="store_true", help="scan every site of the late ribbon")
    args = parser.parse_args()
    if args.bits.count("0") > 4:
        parser.error("Full source comparison requires at most four cold positions.")
    print("Physical panels at each exit, arrival order")
    for index, row in enumerate(panels(args.bits)):
        print(f"{index:3}   {text(row.west)}")
    print("Late observations compared with raw cyclic-tag pops")
    for e, p, tape in trial(args.bits, args.d, literal=args.literal):
        print(f"pass {e:2}   phase {p}   {len(tape):6} bits")


if __name__ == "__main__":
    main()
