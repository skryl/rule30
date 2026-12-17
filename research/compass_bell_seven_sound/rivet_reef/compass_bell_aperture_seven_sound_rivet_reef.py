"""All-tick replay of a period-13 receiver on an ordinary Canal row."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, lay
from research.watch_head_canal.anthem.watch_head_canal_anthem import NEGATIVE, POSITIVE


class Contact(NamedTuple):
    tick: int
    a: int
    c: int
    b: int


class Result(NamedTuple):
    contacts: tuple[Contact, ...]
    highs: tuple[int, ...]
    warning: int | None
    arrival: int | None
    low: int | None
    alarm: int | None
    vertical: int | None


def board(n, a):
    """A single sender input at 41*(8+13*n)+49."""
    if n < 0 or a not in (0, 1):
        raise ValueError("expected n >= 0 and one bit")
    return lay(8+13*n, POSITIVE if a else NEGATIVE)


def panel(bits, right="0"):
    """Literal controls at sites 7 and 10, with any periodic right exterior."""
    if bits not in ("00", "01", "10", "11"):
        raise ValueError("expected two bits")
    z = 0x1C08 + 64*int(bits[0]) + 512*int(bits[1])
    return Row(f"{z:017b}"[::-1], 1, "".join(str(c >> 8 & 1) for c in COLUMNS), right)


def replay(initial, through, flip=None):
    """Raw cone, including both endpoints. Stop counting contacts on first 0010.

    The optional edit (tick, site) is made before observation on that row.
    Continue monitoring the vertical word for the entire interval.
    """
    if through < 0 or flip is not None and not 0 <= flip[0] <= through:
        raise ValueError("invalid interval")
    lo, hi = -11-through, 4+through
    x = int("".join(str(initial[i]) for i in range(hi, lo-1, -1)), 2)
    contacts, highs = [], []
    warning = arrival = low = alarm = vertical = None
    history = 0
    for t in range(through+1):
        if flip is not None and t == flip[0]:
            if not lo+t <= flip[1] <= hi-t:
                raise ValueError("edit outside observation cone")
            x ^= 1 << (flip[1]-lo)
        cells = x >> (-11-lo)
        history = ((history << 1) | (cells & 1)) & 31
        if vertical is None and t >= 4 and history == 4:
            vertical = t
        if alarm is None:
            if cells >> 8 & 7 == 1:  # 100 on -3..-1, low bit first
                a, c, b = (cells >> i & 1 for i in (13, 14, 15))
                contacts.append(Contact(t, a, c, b))
                if warning is None and (a or not b):
                    warning = t
            if arrival is None and cells >> 11 & 3 == 2:
                arrival = t
            if cells >> 7 & 15 == 9:
                if cells >> 11 & 1:
                    highs.append(t)
                elif low is None:
                    low = t
            if cells >> 8 & 15 == 4:
                alarm = t
        x = (x << 1) ^ (x | (x >> 1))
    return Result(tuple(contacts), tuple(highs), warning, arrival, low, alarm, vertical)


def main():
    parser = ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--sender", type=int, choices=(0, 1))
    source.add_argument("--panel", choices=("00", "01", "10", "11"))
    parser.add_argument("--n", type=int, default=0)
    parser.add_argument("--through", type=int, default=5000)
    parser.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    args = parser.parse_args()
    initial = board(args.n, args.sender) if args.panel is None else panel(args.panel)
    result = replay(initial, args.through, args.flip)
    print("contacts", len(result.contacts), "last", result.contacts[-1:])
    print("highs", len(result.highs))
    for key in ("warning", "arrival", "low", "alarm", "vertical"):
        print(key, getattr(result, key))


if __name__ == "__main__":
    main()
