"""A phase-free single-column readout of every head of the Fresh cyclic tag program."""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay.mealy.double_relay_mealy import Instruction, observe, program
from research.double_relay.port_admission.double_relay_port_admission import LABELS, TARGET, _pack, _pair, rotate
from research.double_relay.port_fresh.double_relay_port_fresh import rail, source, start
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import install as seed, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.rule30.rule30 import binary


def orient(z, p):
    return z[::-1] if p == 5 else z


def _select(z, digits, p):
    if p < 4:
        return rail(z[0])[p] if p < 2 else rail(z[1])[p-2]
    k = p-4
    if k < len(digits):
        return digits[k]
    k -= len(digits)
    if k < 4:
        return ("1"+z+"1")[k]
    return str(int(z == TARGET[k-4]))


def cycle(digits):
    """Compute four-entry truth tables without advancing any cyclic tag source."""
    width = len(binary(digits))+14
    steps = []
    for p in range(width):
        labels = [orient(z, p) for z in LABELS[1:]]
        emit = "".join(_select(z, digits, p) for z in labels)
        move = tuple(_pack(rotate(z) if p+1 == width else orient(z, p+1)) for z in labels)
        steps.append(Instruction(emit, move))
    return tuple(steps)


def instructions(initial, later, count):
    _natural(count)
    if len(binary(initial)) != len(binary(later)) or not count:
        raise ValueError("expected equal lengths and a positive count")
    first, rest = cycle(initial), cycle(later)
    return (first+rest*(count//len(first)))[:count]


@lru_cache(maxsize=3)
def _tape(initial, later, count, backend):
    return tape(program(instructions(initial, later, count)), backend)


def install(initial, later, count, pair="11", *, backend="auto"):
    _pair(pair)
    return Installation(seed(_tape(initial, later, count, backend), _pack(pair)), 10, 3*count)


def point(length, remove, k=0):
    _natural(length, k)
    if remove not in ("A", "B"):
        raise ValueError("expected A or B")
    return 4*k*(length+14)+(4 if remove == "A" else 5)


def heads(hits):
    return "".join(str(b) for _, _, b in hits)


def reference(initial, later, count, pair):
    """Used only after observing the physical column."""
    return "".join(w[0] for _, w in source(later).states(start(initial, pair), count-1))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", nargs="?", default="1")
    parser.add_argument("later", nargs="?", default="0")
    parser.add_argument("--count", type=int)
    args = parser.parse_args()
    count = args.count if args.count is not None else len(args.initial)+14
    if len(args.initial) != len(args.later) or count < 6:
        parser.error("this example needs equal lengths and at least six steps")
    part = install(args.initial, args.later, count)
    for remove, pair in ((None, "11"), ("A", "01"), ("B", "10")):
        j = point(len(args.initial), remove) if remove else None
        hits = observe(part, edit=j)
        want = reference(args.initial, args.later, count, "11")
        if j is not None:
            want = want[:j]+reference(args.initial, args.later, count, pair)[j:]
        if heads(hits) != want:
            raise AssertionError("tag head mismatch")
        print("Remove", remove, "heads", heads(hits), "frames", len(hits))
