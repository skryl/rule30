"""Four-cell Rule 110 ring on one Rule 30 orbit, with optional causal tests."""
import argparse
from dataclasses import dataclass

from research.double_relay.reel.double_relay_reel import rule
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row, binary

WEST = "01011110000110"
CODES = (28369, 7202, 20058, 11313, 28875, 2139, 21073, 16081,
         61190, 41041, 50567, 40145, 61569, 48849, 56529, 34433)
COMMAND = 175
STRUCK = {"0000": "0111", "0111": "0000", "1101": "0000",
          "1011": "1011", "1110": "1110"}


def code(word):
    """Encode the four logical digits and twelve auxiliary sites."""
    if len(binary(word)) != 4:
        raise ValueError("expected four binary digits")
    return CODES[int(word, 2)]


def pack(word):
    """Physical sites 12 through 15 in ascending order."""
    a, b, c, d = map(int, binary(word))
    v = c ^ ((1-d) | a)
    return f"{(1-b) ^ (v | (1-d))}{v}{1-d}{a}"


def read(packet):
    """Use A,D at the initial tick, B,C one tick later."""
    after = evolve(packet, 1)
    return (f"{packet >> 15 & 1}{1 ^ (after >> 12 & 1)}"
            f"{after >> 13 & 1}{1 ^ (packet >> 14 & 1)}")


def update(word):
    """Periodic boundaries on the logical four-cell ring."""
    a, b, c, d = map(int, binary(word))
    return f"{rule(d,a,b)}{rule(a,b,c)}{rule(b,c,d)}{rule(c,d,a)}"


def start(word, right="0"):
    return Row("1" + f"{code(word):016b}"[::-1], -1, WEST, right)


@dataclass(frozen=True)
class Visit:
    tick: int
    origin: int
    packet: int
    actual: str
    operand: str
    pulsed: bool
    result: str


def replay(word, turns, *, right="0", replace=None, flip=(), pulse=()):
    """Evolve the entire required cone without reloading any command.

    replace maps a visit to a whole new code. flip reverses a cycle
    canonically at tick 5k. pulse toggles only the B contact at tick
    5k+1, testing a noncanonical intervention in the ongoing turn.
    """
    replace = {} if replace is None else replace
    flip, pulse = set(flip), set(pulse)
    edits = set(replace) | flip | pulse
    if turns < 1 or any(not 0 <= k < turns for k in edits):
        raise ValueError("expected positive turns and in-range edits")
    if len(edits) != len(replace)+len(flip)+len(pulse):
        raise ValueError("use at most one edit at each visit")
    row = start(word, right)
    lo, hi = -8*turns, 15+2*turns
    x = int("".join(str(row[j]) for j in range(hi, lo-1, -1)), 2)
    visits = []
    for k in range(turns):
        i = -lo-8*k
        if (x >> (i-8)) & 255 != COMMAND:
            raise AssertionError(f"lost western command at visit {k}")
        packet = (x >> i) & 65535
        actual = read(packet)
        if packet != code(actual):
            raise AssertionError(f"noncanonical packet at visit {k}")
        if k in replace:
            x ^= (packet ^ code(replace[k])) << i
        if k in flip:
            if actual in ("0111", "1101"):
                x ^= 1 << (i+15)
            elif actual in ("1011", "1110"):
                x ^= 1 << (i+14)
            else:
                raise ValueError(f"no canonical phase flip at {actual}")
        operand = read(x >> i)
        if code(operand) != (x >> i) & 65535:
            raise AssertionError("noncanonical input edit")
        x = evolve(x, 1)
        if k in pulse:
            if operand not in STRUCK:
                raise ValueError(f"uncertified contact intervention at {operand}")
            x ^= 1 << (i+12)
            expected = STRUCK[operand]
        else:
            expected = update(operand)
        x = evolve(x, 4)
        result = (x >> (i-8)) & 65535
        if result != code(expected):
            raise AssertionError(f"incorrect packet at visit {k+1}")
        visits.append(Visit(5*k, -3*k, packet, actual, operand, k in pulse, read(result)))
    return visits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("-n", type=int, default=8)
    parser.add_argument("--flip", type=int, action="append", default=[],
                        help="toggle a single cell to reverse a cycle at this visit")
    parser.add_argument("--pulse", type=int, action="append", default=[],
                        help="toggle only the B contact one tick into this visit")
    args = parser.parse_args()
    for v in replay(args.word, args.n, pulse=args.pulse, flip=args.flip):
        action = "pulse" if v.pulsed else "turn "
        print(f"t={v.tick:3} J={v.origin:4}  {v.actual}  input {v.operand}  {action}  {v.result}")


if __name__ == "__main__":
    main()
