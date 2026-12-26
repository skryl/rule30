"""A phase-changing strip followed by two raw initial operands.

The first changed trit and the two following writes occur at the same
physical site. The receiver that finds the first change is moving.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


CONVERTER = int(
    "155419b35865cc15cf2d719ea276acb02c34b77226823646665fd54c9434afb15ea234b2"
    "dc6e9b20c635a0eb1c0a3406004374d8ac8cd3af0dcb3d6e36be970df1fbe6505d61a83c71c8",
    16,
)


class Reading(NamedTuple):
    engine: str
    contact: int | None
    site: int | None
    cells: str
    checked: int


def converter():
    # Start the 589 rays in phase four. The first four Q trits are 0001.
    x = CONVERTER
    for q in (0, 0, 0, 1):
        x ^= (x << 1) | (x << 2) | ((1 << q)-1)
    return f"{x % (1 << 589):0589b}"


def board(bits, p, q, fire=True):
    if p not in (0, 1) or q not in (0, 1):
        raise ValueError("expected two bits")
    form = binary(bits) + "0"*(202*len(bits))
    x = counter.board(form, fire)
    patch = f"{q}{p}" + converter() + counter.slot(0, 28) + counter.slot(0, 23)
    return Row(patch + x.data, -2022, "0", x.right)


def date(bits):
    k = 3416*len(bits)+bits.count("1")
    return 1435 + 58*(k//2) + 52*(k % 2)


def observe(bits, p, q, *, fire=True, edit=False, backend="auto"):
    x = board(bits, p, q, fire)
    if edit and not fire:
        raise ValueError("an intervention needs the active input")
    # All ordinary windows are determined by length. Only the diagnostic
    # replay uses the known contact time to invert the first generated write.
    bound = date("1"*len(bits))+5
    windows = [(t, t-2022, 4) for t in range(bound)]
    flip = (date(bits)+1, date(bits)-2020) if edit else None
    engine, raw = sample(x, windows, backend, flip=flip)
    mark = next((j for j, s in enumerate(raw)
                 if int(s[1]) != p and s[2:] != "01"), None)
    expected = date(bits) if fire else None
    if mark != expected:
        raise AssertionError((mark, expected))
    end = mark if fire else bound
    for i, s in enumerate(raw[:end]):
        if min(int(s[2:], 2), 2) != 2-i % 2:
            raise AssertionError(("wrong quiet trit", i, s))
    if not fire:
        return Reading(engine, None, None, "", bound)
    a, b = bits.count("1") % 2, bits.count("1")//2 % 2
    cells = "".join(raw[mark+i][2-i] for i in range(3))
    ans = (q ^ b if p else 1 ^ q ^ a) ^ edit
    if cells != f"{a}{1 ^ p ^ a}{ans}":
        raise AssertionError((bits, p, q, mark, cells))
    return Reading(engine, mark, mark-2020, cells, bound)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("p", choices=(0, 1), type=int)
    parser.add_argument("q", choices=(0, 1), type=int)
    parser.add_argument("--idle", action="store_true")
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(observe(args.bits, args.p, args.q, fire=not args.idle,
                  edit=args.edit, backend=args.backend))


if __name__ == "__main__":
    main()
