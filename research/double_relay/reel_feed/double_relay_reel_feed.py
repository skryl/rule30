"""Two live operands and one freshly admitted digit per 26 Rule 30 ticks."""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.reel_nand.double_relay_reel_nand import _load
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row, binary

KEY = (771623, 771637)
PROGRAM = (6408515057, 6408515041)
SITES = {"A": 3, "B": 7, "C": 4}


def digits(word):
    if len(binary(word)) != 3:
        raise ValueError("expected three binary digits A B C")
    return tuple(map(int, word))


def code(word):
    a, b, c = digits(word)
    return 35 + 8*a + 128*b + 16*c


def read(x):
    return "".join(str((x >> i) & 1) for i in SITES.values())


def update(word, fresh):
    a, b, c = digits(word)
    if fresh not in (0, 1):
        raise ValueError("expected a binary admission")
    return f"{(1 ^ (a & b)) if c else a}{int(a == c)}{fresh}"


def prepare(fresh, target):
    """Compile the west for this digit, independently of all packet sites."""
    y = _load(KEY[fresh], 26, 15, target)
    z = _load(12383, 15, 11, y)
    if z[-3:] != "110":
        raise AssertionError("wrong packet header")
    return z[:-3]


@lru_cache(maxsize=32)
def west(stream):
    """Finite truncation of the stream compiler in increasing site order."""
    target = ""
    for h in reversed(binary(stream)):
        target = prepare(int(h), target)
    return target


def start(word, stream, right="0"):
    w = west(stream)
    return Row(w+f"{code(word):08b}"[::-1], -len(w), "0", right)


@dataclass(frozen=True)
class Visit:
    tick: int
    origin: int
    actual: str
    operand: str
    wire: int
    middle: int
    contact: int
    result: str


def replay(word, stream, *, right="0", edits=None, port=False):
    """Run the actual inverse-prepared cone.

    edits maps visit indices to packet letters. port toggles only the
    last incoming physical wire. The one-turn guarantee for that wire
    excludes the more distant western program after the comparison.
    """
    edits = {} if edits is None else edits
    if not binary(stream) or any(not 0 <= k < len(stream) for k in edits):
        raise ValueError("need a nonempty stream with in-range edits")
    if any(letter not in SITES for letter in edits.values()):
        raise ValueError("edit A, B or C")
    row = start(word, stream, right)
    hi = 7+14*len(stream)
    x = int("".join(str(row[j]) for j in range(hi, row.start-1, -1)), 2)
    visits = []
    for k, h in enumerate(map(int, stream)):
        i = 38*(len(stream)-k)
        if (x >> (i-38)) & ((1 << 38)-1) != PROGRAM[h]:
            raise AssertionError(f"lost command at visit {k}")
        actual = read(x >> i)
        if (x >> i) & 255 != code(actual):
            raise AssertionError(f"lost packet at visit {k}")
        if k in edits:
            x ^= 1 << (i+SITES[edits[k]])
        if port and k+1 == len(stream):
            x ^= 1 << (i-34)
            h ^= 1
        wire = (x >> (i-34)) & 1
        if wire != 1-h:
            raise AssertionError("wrong western literal")
        operand = read(x >> i)
        x = evolve(x, 11)
        m = (x >> (i-12)) & 15
        if (x >> (i-38)) & ((1 << 26)-1) != KEY[h]:
            raise AssertionError(f"wrong restoration at visit {k}")
        x = evolve(x, 1)
        contact = (x >> (i-11)) & 1
        expected = update(operand, h)
        if contact == int(expected[0]) or m != {"10": 6, "01": 3, "11": 11}[expected[:2]]:
            raise AssertionError(f"wrong physical branch at visit {k}")
        x = evolve(x, 14)
        new = (x >> (i-38)) & 255
        if new != code(expected):
            raise AssertionError(f"wrong regenerated packet at visit {k}")
        visits.append(Visit(26*k, -12*k, actual, operand, wire, m, contact, read(new)))
    return visits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="initial A B C")
    parser.add_argument("stream", help="later C digits, in order")
    parser.add_argument("--edit", nargs=2, action="append", default=[], metavar=("TURN", "DIGIT"))
    parser.add_argument("--port", action="store_true", help="flip the last western literal")
    args = parser.parse_args()
    edits = {int(k): v for k, v in args.edit}
    for v in replay(args.word, args.stream, edits=edits, port=args.port):
        print(f"t={v.tick:4} J={v.origin:4}  {v.actual}  input {v.operand}  "
              f"west {v.wire}  M={v.middle:2}  next {v.result}")


if __name__ == "__main__":
    main()
