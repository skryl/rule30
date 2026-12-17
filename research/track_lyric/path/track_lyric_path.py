"""Uniform paths on ordinary Rule 30 rows, with no edits or runtime feedback."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

UNIT = 1 << 19
PIN = 69556


def echo(tick, origin, warm=0, rate=1, phase=0):
    """Recover a clocked historical reading after enough dyadic epochs."""
    if tick < 0 or warm < 0 or rate < 1 or phase not in range(rate):
        raise ValueError("expected a nonnegative tick and warmup, and a valid phase")
    n = max(0, tick.bit_length()-1)
    base = 1 << n
    v = max(0, tick-base)
    if warm <= n and v <= n and v % rate == phase:
        return base + origin
    return tick + n + warm


def leap(tick):
    """The Append path for a blank east starting at site eight."""
    if tick < 0:
        raise ValueError("expected a nonnegative tick")
    return -8 if (tick & (UNIT-1)) == PIN else tick+8


def pin(tick, warm=0):
    return echo(tick, -8, warm, UNIT, PIN)


def idle(west, width=32, backend="auto"):
    """Compile the first low west of the active region at each raw phase.

    The input contains the western stock in increasing site order through
    site -1. All samples have complete backward cones in this stock.
    """
    if width < 1 or len(west) < 2*UNIT+width-2:
        raise ValueError("insufficient western prefix for all raw phases")
    row = Row(west, start=-len(west))
    windows = ((d, -UNIT-width+1, width) for d in range(UNIT))
    engine, raw = sample(row, windows, backend)
    offsets = [word[::-1].find("0") for word in raw]
    if -1 in offsets:
        raise ValueError(f"no idle low at phase {offsets.index(-1)} in this width")
    return engine, offsets


def common(wests, backend="auto", widths=(64,)):
    """Find the first common low with all earlier offsets ruled out.

    Each pass samples only phases unresolved by the preceding pass.
    Input slices are read in positive spatial order. The low bit
    of each sample is the rightmost cell in that interval.
    """
    stocks = list(wests)
    if not stocks or not widths or min(widths) < 1:
        raise ValueError("expected western stocks and positive widths")
    if any(len(west) < 2*UNIT+sum(widths)-2 for west in stocks):
        raise ValueError("insufficient common cone")
    base = 0
    offsets = [-1]*UNIT
    todo = list(range(UNIT))
    for width in widths:
        mask = [0]*len(todo)
        for west in stocks:
            row = Row(west, start=-len(west))
            windows = ((d, -UNIT-base-width+1, width) for d in todo)
            _, raw = sample(row, windows, backend)
            for i, word in enumerate(raw):
                mask[i] |= int(word, 2)
            del raw
        for d, value in zip(todo, mask):
            first = (value ^ (value+1)).bit_length()-1
            if first < width:
                offsets[d] = base+first
        todo = [d for d in todo if offsets[d] < 0]
        if not todo:
            return offsets
        base += width
    raise ValueError(f"no common low at phase {todo[0]} in this width")


def guard(backend="auto"):
    """One 19-bit table shared by every guard length, checked on four stems."""
    from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import western
    stocks = []
    for i in range(4):
        gates = ("00",)*i+("01",)*(3-i)
        stocks.append(western(backend, drain=True, depth=3, gate=gates[0], following=gates[1:]))
    return bytes(common(stocks, backend))


def append_offsets(backend="auto"):
    """One address table for every pair of legal Append commands.

    Only the rightmost 8192 cells of the third slot can enter these cones.
    The third command is fixed by the second slot's successor class.
    """
    from functools import lru_cache
    from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
        PREFIX_TAILS, REFERENCE_LATE, _frame, prefix_stock,
    )

    @lru_cache(maxsize=16)
    def stem(text):
        if len(text) == 1:
            return prefix_stock(text, backend)[-8192:]
        if text[0] == "R":
            tail, dest = REFERENCE_LATE, (3, 1, 0, 2)
        else:
            tail, dest = PREFIX_TAILS["A" if text[0] == "E" else text[0]], (1, 0, 1, 1)
        return _frame(stem(text[1:]), backend, True, tail, "high", dest)

    contexts = "000 100 010 110 0ER 1ER ERR RRR".split()
    return common(map(stem, contexts), backend, widths=(256, 768, 2048, 5120))


def append_address(table, tick):
    """One byte per phase. Route the active phase directly to the pin."""
    if tick < 0 or len(table) != UNIT:
        raise ValueError("invalid tick or Append table")
    d = tick & (UNIT-1)
    if d == PIN:
        return -8
    return -UNIT-table[d]


def pack(offsets):
    """Little-endian 5-bit offsets, eight consecutive phases per five bytes."""
    if len(offsets) != UNIT or any(not 0 <= value < 32 for value in offsets):
        raise ValueError("expected 524288 offsets of five bits each")
    return b"".join(sum(offsets[i+j] << (5*j) for j in range(8)).to_bytes(5, "little")
                    for i in range(0, UNIT, 8))


def address(table, tick):
    """One 19-bit residue and a 5-bit lookup. No dynamic orbit queries."""
    if tick < 0 or len(table) != 5*UNIT//8:
        raise ValueError("invalid tick or packed table")
    d = tick & (UNIT-1)
    if d == PIN:
        return -8
    i, shift = divmod(5*d, 8)
    r = (int.from_bytes(table[i:i+2], "little") >> shift) & 31
    return -UNIT-r


def witness(west, backend="auto"):
    """Read the only empirical premise of TrackLyricDrainWitness."""
    if len(west) < 593396-168:
        raise ValueError("insufficient stock for the pickup")
    east = "0000" + "0100000000000000"*37098
    row = Row(west + "01001100" + east, start=-len(west))
    engine, raw = sample(row, [(593396, 168, 1)], backend)
    return engine, raw[0]


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path, help="write the packed address table")
    cli.add_argument("--backend", default="auto")
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--control", action="store_true", help="select the Reference west")
    modes.add_argument("--guard", action="store_true", help="use a shared guard table")
    modes.add_argument("--append", action="store_true", help="use the eight Append contexts")
    opts = cli.parse_args()
    if opts.append:
        offsets = append_offsets(opts.backend)
        table = bytes(offsets)
        for d, value in enumerate(offsets):
            if append_address(table, d) != (-8 if d == PIN else -UNIT-value):
                raise AssertionError("Append table mismatch")
        print("append", len(table), "bytes", "max offset", max(offsets), sha256(table).hexdigest())
        if opts.output is not None:
            opts.output.write_bytes(table)
        return
    if opts.guard:
        table = guard(opts.backend)
        print("guard", len(table), "bytes", "max offset", max(table), sha256(table).hexdigest())
        if opts.output is not None:
            opts.output.write_bytes(table)
        return
    from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import western
    west = western(opts.backend, closed=opts.control, drain=True, depth=3)
    engine, offsets = idle(west, backend=opts.backend)
    table = pack(offsets)
    for d, value in enumerate(offsets):
        if address(table, d) != (-8 if d == PIN else -UNIT-value):
            raise AssertionError("packed table mismatch")
    print(engine, len(table), "bytes", "max offset", max(offsets), sha256(table).hexdigest())
    if not opts.control:
        print("pickup at (593396, 168)", witness(west, opts.backend))
    if opts.output is not None:
        opts.output.write_bytes(table)


if __name__ == "__main__":
    main()
