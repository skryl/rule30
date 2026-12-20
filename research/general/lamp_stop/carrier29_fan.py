"""One live count controls sixteen Boolean outputs on each independent operand."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


# (Age, ray offset) relative to each 715-ray input field.
PROBES = ((43, 64), (46, 63), (43, 62), (45, 62),
          (47, 61), (44, 60), (43, 60), (48, 60),
          (43, 61), (45, 59), (45, 60), (49, 63),
          (44, 62), (50, 61), (49, 61), (43, 63))


def pairs(bits):
    return "".join("10" if b == "1" else "01" for b in binary(bits))


def patch(t, n):
    return [(t+age, t+age-n-r, 1) for age, r in PROBES]


def nominal(prefix, index):
    """Timing and position of one field without consulting operand values."""
    return 6+488*len(prefix)+1005*index, counter.port(len(prefix)+2*index)


class Reading(NamedTuple):
    engine: str
    prefix_flags: str
    nominal: tuple[str, ...]
    original: tuple[str, ...]
    active: tuple[str, ...]


def observe(prefix, data, *, index=None, xor_at=None, backend="auto"):
    """The first set of windows depends only on lengths. Others diagnose delays."""
    prefix, data = binary(prefix), binary(data)
    if index is not None and xor_at is not None:
        raise ValueError("choose one causal edit")
    if not data:
        raise ValueError("at least one data bit required")
    row = counter.board(prefix+pairs(data))
    edit = counter.event(prefix, index) if index is not None else None
    if xor_at is not None:
        if not 0 <= xor_at < len(data):
            raise ValueError("bad index for the XOR edit")
        t, n = nominal(prefix, xor_at)
        end, site, _ = patch(t, n)[6]
        edit = end, site
    flags = []
    for i in range(len(prefix)):
        t = 6+488*i+156
        flags.append((t, t-counter.port(i)-230, 1))
    offset = 29*prefix.count("1")
    extra = 29 if index is not None else 0
    windows = {w for delta in (0, offset, offset+extra)
               for i in range(len(data))
               for t, n in [nominal(prefix, i)]
               for w in patch(t+delta, n)}
    windows = sorted(windows.union(flags))
    engine, samples = sample(row, windows, backend, flip=edit)
    raw = dict(zip(windows, samples))

    def read(delta):
        return tuple("".join(raw[w] for w in patch(t+delta, n))
                     for t, n in (nominal(prefix, i) for i in range(len(data))))

    return Reading(engine, "".join(raw[w] for w in flags), read(0), read(offset),
                   read(offset+extra))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prefix", help="unbalanced counter inputs")
    parser.add_argument("data", help="independent operands")
    edit = parser.add_mutually_exclusive_group()
    edit.add_argument("--raise-at", type=int, help="raise a generated prefix zero")
    edit.add_argument("--flip-xor", type=int, help="flip a generated XOR at the nominal time")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("ordinary", observe(args.prefix, args.data, backend=args.backend))
    if args.raise_at is not None or args.flip_xor is not None:
        print("edited", observe(args.prefix, args.data, index=args.raise_at,
                                xor_at=args.flip_xor, backend=args.backend))


if __name__ == "__main__":
    main()
