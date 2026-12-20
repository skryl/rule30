"""Replay the live unary register on an ordinary Rule 30 orbit.

A compiler emits fixed raw records and a periodic tail. No counters,
partial sums, overflow decisions or calculated contacts enter the row.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import ADAPTER, MINUS
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

GUARDS = (0x6161AED09AFE96204D4CA267CA4F5767901EB87CBDDBEE1DF,
          0x6161AED09ADA5807789EAECF203D70F949EADB3CA4F503117)
CODES = {"+": "11", "-": "00", ".": "10"}
SPOTS = ((0, 5), (7, 10), (3, 4), (0, 3), (9, 11), (2, 0), (3, 3), (9, 9),
         (5, 7), (4, 5), (1, 0), (8, 11), (0, 12), (10, 8), (5, 4), (0, 0))


@lru_cache(maxsize=2)
def word(b: int) -> int:
    """One literal 908-bit word in its tick-zero phase."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return _prepare(PULSE[:4], GUARDS[b], 195) | (_prepare(PULSE[:4], MINUS, 713) << 195)


def _records(program: str) -> int:
    if set(program)-CODES.keys():
        raise ValueError("expected + increment, - decrement or . hold")
    bits = "".join(CODES[c] for c in program)
    return sum(word(int(b)) << (908*i) for i, b in enumerate(bits))


def initial(program: str, period=".") -> Row:
    """Explicit command prefix followed by a nonempty repeating program."""
    if not period:
        raise ValueError("expected a nonempty western period")
    frame = (ADAPTER[0] << 3) | (_records(program) << 22)
    n = 22+1816*len(program)
    left = f"{_records(period):0{1816*len(period)}b}"[::-1]
    return Row(f"{frame:0{n}b}", 1-n, left)


def cell(j: int, delta: int, offset: int) -> tuple[int, int]:
    """Position relative to a command. Ray n at tick t is site t−n."""
    if min(j, delta, offset) < 0:
        raise ValueError("expected nonnegative indices")
    t = 4+1275*j+delta
    return t, t-(22+1816*j+offset)


def alarm(j: int) -> tuple[int, int]:
    return cell(j, 3, 4)


def observe(row: Row, length: int, *, flip=None, backend="auto"):
    """Return raw zero tests, XOR results, alarms, and later alarm copies.

    Results after the first underflow in the unmodified run are unspecified.
    The optional intervention toggles the alarm at the selected command.
    """
    if length <= 0 or (flip is not None and flip not in range(length)):
        raise ValueError("expected a positive length and a flip inside the run")
    windows = [(*cell(j, t, n), 1) for j in range(length)
               for t, n in ((1, 0), (3, 3), (3, 4), (633, 912))]
    engine, raw = sample(row, windows, backend, flip=alarm(flip) if flip is not None else None)
    return engine, tuple("".join(raw[i::4]) for i in range(4))


def tables(row: Row, j: int, *, backend="auto") -> str:
    """Return one cell per Boolean function in increasing truth-table order."""
    order = sorted(range(16), key=lambda g: SPOTS[g])
    _, raw = sample(row, [(*cell(j, *SPOTS[g]), 1) for g in order], backend)
    return "".join(raw[order.index(g)] for g in range(16))


def pulses(row: Row, j: int, count: int, *, backend="auto") -> str:
    """Read a chosen number of front periods directly before a word."""
    if count <= 0:
        raise ValueError("expected a positive observation count")
    t, x = cell(j, 0, 0)
    _, raw = sample(row, [(t+15*r, x+1+15*r, 1) for r in range(count)], backend)
    return "".join(raw)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="++.-+---")
    args = parser.parse_args()
    row = initial(args.program)
    engine, (zero, xor, alarms, later) = observe(row, len(args.program))
    print("command  tick   site  zero  xor  alarm  later")
    for j, op in enumerate(args.program):
        t, x = alarm(j)
        print(f"{op:>7}  {t:4}  {x:5}  {zero[j]:>4}  {xor[j]:>3}  {alarms[j]:>5}  {later[j]:>5}")
        if alarms[j] == "1":
            break
    print(engine)


if __name__ == "__main__":
    main()
