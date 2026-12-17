"""Run a fixed-address truth table on Bobbin's five original binary rules.

Data arrive least significant bit first. Row order is increasing integer value.
Use --weight for a table indexed by the number of set bits instead.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, P, X, Z
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, scan, send
from research.general.rule30.rule30 import binary


class Read(NamedTuple):
    command: int
    head: str
    written: str


def spread(bits, width, weight=False):
    """Copy each input independently, with no branching on its value."""
    return "".join(b * (width if weight else width << i)
                   for i, b in enumerate(binary(bits)))


def program(data, table, delay):
    if delay < 2:
        raise ValueError("delay must be at least two growth cycles")
    front = binary(data).translate(str.maketrans("01", "10"))
    cards = "".join(("01", "10")[int(b)] + "0"*(delay-2) for b in binary(table))
    return load(front*2 + cards + data*2, 4)


def compile_table(bits, rows, delay=2, weight=False):
    n = len(bits)
    if len(rows) != (n+1 if weight else 1 << n):
        raise ValueError("wrong number of table rows")
    r = len(rows[0])
    if not r or any(len(row) != r for row in rows):
        raise ValueError("need a common positive output width")
    data = spread(bits, r, weight)
    return program(data, "".join(rows), delay)


def commands(n, r, delay=2, weight=False, stage=2):
    """One schedule for all words and tables of these dimensions."""
    if n < 0 or r < 1 or delay < 2 or stage not in range(3):
        raise ValueError("invalid lookup dimensions")
    rows = n+1 if weight else 1 << n
    size, q = (rows-1)*r, rows*r
    length, high = 4*size+delay*q, 2*size+q
    start = 5*length+4 + 15*(delay*length + high*delay*(delay-1)//2)
    date = start + 5*stage*(length+delay*high)
    return tuple(date + 5*(2*size + 2*delay*(size+j) + delay) + (1, 0, 3)[stage]
                 for j in range(r))


def execute(tape, delay, slots):
    """No data or table supplied separately. Check each full sweep against the FIFO."""
    tape = deque(binary(tape))
    slots = set(slots)
    seen = []
    step = 0
    for _ in range(3*delay+4):
        before = scan(step, "".join(tape))
        for _ in range(len(tape)):
            b = tape.popleft()
            put = TABLE[step % 5] if b == "1" else ""
            tape.extend(put)
            if step in slots:
                seen.append(Read(step, b, put))
            step += 1
        if scan(step, "".join(tape)) != send(*before):
            raise AssertionError(("FIFO disagreement", step))
    return tuple(seen)


def stages(bits, rows, delay=2, weight=False):
    """Both output polarities in all three stages of the same unbroken run."""
    tape = compile_table(bits, rows, delay, weight)
    slots = [commands(len(bits), len(rows[0]), delay, weight, s) for s in range(3)]
    got = execute(tape, delay, (k+a for block in slots for k in block for a in (0, 5)))
    want = rows[bits.count("1") if weight else int(bits[::-1] or "0", 2)]
    expected = []
    for block, put in zip(slots, (P, Z, X)):
        for k, b in zip(block, want):
            expected.append(Read(k, b, put if b == "1" else ""))
            expected.append(Read(k+5, str(1-int(b)), put if b == "0" else ""))
    if got != tuple(expected):
        raise AssertionError((got, expected))
    return got


def replay(bits, rows, delay=2, weight=False):
    return stages(bits, rows, delay, weight)[-2*len(rows[0])::2]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bits", nargs="?", default="11")
    ap.add_argument("rows", nargs="?", default="00,10,10,01", help="comma-separated outputs")
    ap.add_argument("--delay", type=int, default=2, help="growth cycles before lookup")
    ap.add_argument("--weight", action="store_true")
    ap.add_argument("--all", action="store_true", help="show intermediate writes and complements")
    args = ap.parse_args()
    rows = args.rows.split(",")
    try:
        signals = stages(args.bits, rows, args.delay, args.weight)
        got = signals[-2*len(rows[0])::2]
        tape = compile_table(args.bits, rows, args.delay, args.weight)
    except ValueError as exc:
        ap.error(str(exc))
    print(f"Input {args.bits!r}, {len(tape)} initial bits, {args.delay} growth cycles")
    for k, b, put in (signals if args.all else got):
        print(f"Command {k} pops {b} and appends {put or 'nothing'}")
    print("Output", "".join(x.head for x in got))


if __name__ == "__main__":
    main()
