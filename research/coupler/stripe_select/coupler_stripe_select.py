"""Two addressed toggles with a literal next address on the same Rule 30 row."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def block(pair, fresh=True):
    p, q = pair
    if p not in (0, 1) or q not in (0, 1):
        raise ValueError("binary records required")
    return (q ^ int(fresh)) | 2 | (12*p) | (96*q) | (7 << 8)


def word(x, width):
    return format(x, f"0{width}b")[::-1]


def inverse(x, width, ticks):
    """Backsolve only the passive tape, before choosing the first address."""
    for _ in range(ticks):
        y = 0
        for i in reversed(range(width)):
            y |= (
                ((x >> i) ^ ((y >> (i+1)) | (y >> (i+2)))) & 1) << i
        x = y
    return x


def prepare(records, ticks=64, fresh=True):
    if ticks < 64 or ticks % 64 or not records:
        raise ValueError("supply a nonempty program and a positive multiple of 64")
    width = x = 0
    for pair in reversed(records):
        value = block(pair, fresh)
        x = inverse(x | (value << width), width+11, ticks)
        if x >> width != value:
            raise AssertionError("failed idle return")
        width += 2*ticks
    return word(x, width)


def replay(records, address, ticks=64, fresh=True, backend="auto", tail=""):
    tape = prepare(records, ticks, fresh)
    row = Row(tape+str(address)+"1"+tail)
    windows = []
    for k in range(len(records)):
        base = len(tape)-(k+1)*2*ticks
        for t in range(k*ticks, (k+1)*ticks+1):
            windows.append((t, base+t, 12))
    engine, frames = sample(row, windows, backend)
    report = []
    for k, (p, q) in enumerate(records):
        trace = frames[k*(ticks+1):(k+1)*(ticks+1)]
        if trace[0] != word(block((p, q), fresh), 12):
            raise AssertionError("record not restored")
        hit = next(i for i, frame in enumerate(trace) if frame[11] == "1")
        if hit != ticks-5 or int(trace[hit][10]) != 1-address:
            raise AssertionError("first hit or address")
        out = trace[hit+5]
        selected = p if address else q
        a, b = p ^ address, q ^ (1-address)
        expected = f"{int(fresh)^selected}1{a}{a}0{b}{b}"
        if out[:7] != expected:
            raise AssertionError((k, address, out, expected))
        report.append(((k+1)*ticks, address, p, q, a, b, int(out[0])))
        address = int(out[0])
    return engine, report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="*", default=["10", "00", "11", "01", "10"])
    parser.add_argument("--address", type=int, choices=(0, 1), default=1)
    parser.add_argument("--ticks", type=int, default=64)
    parser.add_argument("--old", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    records = [tuple(map(int, bits)) for bits in args.records]
    engine, results = replay(records, args.address, args.ticks, not args.old, args.backend)
    print(engine, " tick  input  before  after  next")
    for t, b, p, q, u, v, c in results:
        print(f"{t:11}  {b:5}      {p}{q}     {u}{v}  {c:4}")


if __name__ == "__main__":
    main()
