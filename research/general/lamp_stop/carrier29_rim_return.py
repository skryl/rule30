"""A physical return from a divided count to a fresh bank in the same code."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rearm as reg
from research.general.lamp_stop import carrier29_rim as rim
from research.general.lamp_stop import carrier29_rim_choice as receiver
from research.general.lamp_stop.carrier29_twist import Banks, read, schedule
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Observation(NamedTuple):
    engine: str
    pins: str
    counts: tuple[int, ...]


@cache
def idle():
    """The 3,886 ticks that do not depend on either the bank choice or count."""
    return tuple(sum(int(rim.MODE[i % 58] == q) << i for i in range(3886))
                 for q in "12")


def bank_payload(banks, payload):
    """Install a single independent pair of words ahead of an arbitrary suffix."""
    pairs = banks.pairs()
    size = len(pairs)
    payload = reg.preload(0, 29*size, payload)
    payload = receiver.mount("1", payload)
    for x, y in reversed(pairs):
        for bit in (y, x):
            payload = reg.preload(5, 488, payload)+counter.slot(int(bit), 0)
    payload = reg.preload(22*size+1, 1834*size+144, payload)
    return payload+pair.field(banks.lines()+pair.RELEASE, 0)


def setup(banks, payload):
    payload = bank_payload(banks, payload)
    payload = reg.preload(2, 375, payload)+pair.field("101011101111", 28)
    return reg.preload_columns(idle(), 3886, payload)+receiver.terminator(0)


def board(bits, program):
    word = binary(bits)*2+"1"
    src = counter.board(word)
    payload = ""
    for banks in reversed(program):
        payload = setup(banks, payload)
    patch = reg.preload(23+5*len(word), 6+488*len(word), payload)
    return Row(patch+src.data, src.start-len(patch), src.left, src.right)


def observe(bits, program, *, edit=None, backend="auto"):
    """Observe old counts and decisions, even when their time intervals overlap."""
    program = tuple(program)
    if edit is not None and not 0 <= edit < len(program):
        raise ValueError("bank index out of range")
    row = board(bits, program)
    windows, histories, pins = set(), [], []
    size = 2*len(bits)+1
    t, n = 6+488*size, counter.port(size)
    bound = len(bits)
    for banks in program:
        pin = (t+4125, t+4125-n-5717, 1)
        windows.add(pin)
        pins.append(pin)
        dates = [t+3886+58*i for i in range(bound+1)]
        history = [(s, s+1-n-5410, 2) for s in dates]
        histories.append(history)
        windows.update(history)
        bound = len(banks.positive)
        n += 6816+3918*bound
        t += 4893+2839*bound
    final = schedule(windows, n, t, 2*bound+1, 4)
    windows = sorted(windows)
    flip = None if edit is None else pins[edit][:2]
    engine, data = sample(row, windows, backend, flip=flip)
    raw = dict(zip(windows, data))
    counts = []
    for history in histories:
        i = next(i for i, key in enumerate(history) if raw[key] != "00")
        if raw[history[i]] != "01":
            raise AssertionError("bad divider marker")
        counts.append(i)
    code = read(raw, final, True).count
    if not code % 2:
        raise AssertionError("bad final register")
    counts.append(code//2)
    return Observation(engine, "".join(raw[key] for key in pins), tuple(counts))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("banks", nargs="+", help="two equal length words POSITIVE,ZERO")
    parser.add_argument("--edit", type=int, help="invert this generated decision (zero-based)")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    program = tuple(Banks(*v.split(",")) for v in args.banks)
    result = observe(args.bits, program, edit=args.edit, backend=args.backend)
    print(result)
    # Count only after the row, observation windows and full orbit are determined.
    counts, pins = [args.bits.count("1")], ""
    for i, banks in enumerate(program):
        high = counts[-1] > 0
        pins += str(int(high))
        chosen = banks.positive if high ^ (args.edit == i) else banks.zero
        counts.append(chosen.count("1"))
    if (result.pins, result.counts) != (pins, tuple(counts)):
        raise SystemExit("wrong return")


if __name__ == "__main__":
    main()
