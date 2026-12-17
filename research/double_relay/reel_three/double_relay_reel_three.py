"""A stationary period-38 west and three adjacent moving Rule 110 cells."""
import argparse
from dataclasses import dataclass

from research.double_relay.reel.double_relay_reel import rule
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row

WEST = "00000100110100100100110000010001010000"
CODES = (80, 1033, 622, 1776, 282, 1520, 942, 2032)
COMMAND = 19


def code(word):
    """Return the complete eleven-bit packet, including the auxiliary sites."""
    if not isinstance(word, str) or len(word) != 3 or set(word)-{"0", "1"}:
        raise ValueError("expected three binary cells")
    return CODES[int(word, 2)]


def read(packet):
    return "".join(str((packet >> i) & 1) for i in (8, 9, 10))


def update(word):
    a, b, c = map(int, word)
    return f"{rule(0, a, b)}{rule(a, b, c)}{rule(b, c, 0)}"


def start(word, right="0"):
    return Row(f"{code(word):011b}"[::-1], 0, WEST, right)


@dataclass(frozen=True)
class Visit:
    tick: int
    origin: int
    packet: int
    actual: str
    operand: str
    result: str


def replay(word, turns, *, right="0", replace=None, pin=None):
    """Direct finite-cone evolution. Optional comparisons replace the code
    or flip a single tested raw site at the specified zero-based visits.
    """
    replace = {} if replace is None else replace
    pin = {} if pin is None else pin
    if turns < 1 or any(not 0 <= k < turns for k in set(replace) | set(pin)):
        raise ValueError("need positive turns with in-range substitutions")
    if set(replace) & set(pin):
        raise ValueError("use one intervention per visit")
    row = start(word, right)
    lo, hi = -10*turns, 10+2*turns
    x = int("".join(str(row[j]) for j in range(hi, lo-1, -1)), 2)
    visits = []
    for k in range(turns):
        i = -lo-10*k
        if (x >> (i-10)) & 1023 != COMMAND:
            raise AssertionError(f"lost western command at visit {k}")
        packet = (x >> i) & 2047
        actual = read(packet)
        if packet != code(actual):
            raise AssertionError(f"damaged input at visit {k}")
        if k in replace:
            x ^= (code(replace[k]) ^ packet) << i
        elif k in pin:
            if (pin[k] == "A" and actual in ("001", "011", "111")):
                x ^= 1 << (i+8)
            elif pin[k] == "B" and actual in ("101", "111"):
                x ^= 1 << (i+9)
            else:
                raise ValueError(f"uncertified single-site edit for {actual}")
        operand = read(x >> i)
        x = evolve(x, 6)
        new = (x >> (i-10)) & 2047
        if new != code(update(operand)):
            raise AssertionError(f"wrong regenerated packet at visit {k}")
        visits.append(Visit(6*k, -4*k, packet, actual, operand, read(new)))
    return visits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("-n", type=int, default=6)
    parser.add_argument("--edit", type=int, default=0, help="zero-based visit for the edit")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pin", choices=("A", "B"))
    group.add_argument("--replace", help="new triple at the edit")
    args = parser.parse_args()
    pin = {args.edit: args.pin} if args.pin else {}
    replace = {args.edit: args.replace} if args.replace else {}
    for v in replay(args.word, args.n, pin=pin, replace=replace):
        print(f"t={v.tick:3} J={v.origin:4}  {v.actual}  input {v.operand}  next {v.result}")


if __name__ == "__main__":
    main()
