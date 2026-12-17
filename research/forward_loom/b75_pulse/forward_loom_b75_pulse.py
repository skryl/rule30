"""A continuously renewed physical 11001 to 000 receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

ORIGIN = 17391347
VALID = (0, 3, 7, 11, 16, 19, 23, 24, 27, 31)


def board(value=ORIGIN, right="0"):
    """The positive sites hold the integer, least significant bit first."""
    if value < 0 or value & 31 not in VALID:
        raise ValueError("invalid low five bits")
    cells = f"{value:0{max(5, value.bit_length())}b}"[::-1]
    return Row("101010111"[::-1]+cells, -8, "0111111", binary(right))


@dataclass(frozen=True)
class Reading:
    backend: str
    packets: tuple[int, ...]
    pops: tuple[int, ...]
    reports: tuple[int, ...]


def replay(value=ORIGIN, rounds=30, *, right="0", cancel=None, backend="auto"):
    """Check every window fitting in the horizon, without clocked filtering."""
    if rounds < 1 or (cancel is not None and not 0 <= cancel < rounds):
        raise ValueError("invalid number of rounds or edit index")
    row = board(value, right)
    edit = None if cancel is None else (8*cancel, 5)
    method, rows = sample(row, [(t, 0, 6) for t in range(rounds*8)], backend, flip=edit)
    if edit is not None:
        i = edit[0]
        if rows[i][1:] != "11001":
            raise ValueError("no packet to cancel")
        rows[i] = rows[i][:5]+"0"  # sample() returns the pre-edit tick
    packets = tuple(t for t, r in enumerate(rows) if r[1:] == "11001")
    pops = tuple(t for t, r in enumerate(rows) if r[:3] == "000")
    reports = tuple(t for t in pops if t+80 in pops and t+160 in pops)
    if any(r[0] != str(int(t % 8 != 7)) for t, r in enumerate(rows)):
        raise AssertionError("west was disturbed")
    if any(t % 8 for t in packets) or pops != tuple(t+7 for t in packets):
        raise AssertionError("packets and receipts disagree")
    return Reading(method, packets, pops, reports)


def warning(payload):
    """Thirty actual commands from Track.Timing.warning, with the given payload."""
    x0, x1 = "10000000", "01000000"
    y0, y1 = "00100000", "00010000"
    rules = [y0+"0000", y1+"0000", x0, x1, y0+"0000",
             "".join((y0, y1)[int(b)] for b in binary(payload))+"0000", "", ""]
    tape = "1000000000"
    dates = []
    for k in range(30):
        b, tape = tape[0], tape[1:]
        if b == "1":
            dates.append(k)
            tape += rules[(k+2) % 8]
    if tape:
        raise AssertionError("expected exhaustion")
    return tuple(dates)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--value", type=int, default=ORIGIN)
    parser.add_argument("--rounds", type=int, default=30)
    parser.add_argument("--cancel", type=int)
    args = parser.parse_args()
    print(replay(args.value, args.rounds, cancel=args.cancel))


if __name__ == "__main__":
    main()
