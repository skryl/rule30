"""Read every enabled zero from one stationary Rule 30 column."""
from argparse import ArgumentParser

from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.tempo.double_tape_pent_tempo import literals
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


SITE = -535
FIRST = "01010101111"
SECOND = "10101011111"


def column(row: Row, through: int) -> str:
    """Return the samples at SITE from tick zero through the inclusive bound."""
    _natural(through)
    x = packed(cone(row, SITE-through, SITE+through+1))
    data = bytearray(through+1)
    for t in range(through+1):
        data[t] = 48 + ((x >> (through-t)) & 1)
        x ^= (x >> 1) | (x >> 2)
    return data.decode()


def starts(trace: str, *, second=False) -> list[int]:
    """Start ticks of completed words, including overlapping occurrences."""
    word = SECOND if second else FIRST
    times = []
    i = trace.find(word)
    while i != -1:
        times.append(i)
        i = trace.find(word, i+1)
    return times


def alarms(row: Row, through: int) -> list[int]:
    """Causal alarm ticks, immediately upon reading the eleventh sample."""
    return [t+10 for t in starts(column(row, through))]


def control(*, backend="auto"):
    """A fixed quiet five-pass input containing all attainable ten-bit words."""
    return literals((0, 1, 0, 1, 0), (0, 0, 1, 1, 0), 3, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1001")
    parser.add_argument("mask", nargs="?", default="0110")
    parser.add_argument("--state", type=int, choices=range(5), default=2)
    args = parser.parse_args()
    part = literals(map(int, args.bits), map(int, args.mask), args.state)
    data = column(part.row, part.end+404)
    print("Station labels", part.labels())
    print("Starts at site", SITE, starts(data))
    print("Alternative starts", starts(data, second=True))
    print("Confirmed alarms", [t+10 for t in starts(data)])
