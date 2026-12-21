"""Reread the rounded quotient on a 116-tick clock, then consume its zero bit."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rearm as reg
from research.general.lamp_stop import carrier29_rim as rim
from research.general.lamp_stop import carrier29_rim_return as renewal
from research.general.lamp_stop.carrier29_twist import Banks, read, schedule
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


ROOT = int(
    "36502205759bb94cba318f63286ca85659ec6aad6a140f3e5cf796200b439595"
    "7b81b1bb9aa638d2ac6aab0a0d962bd3c171424310bad670be806948d7b75", 16,
)


class Report(NamedTuple):
    engine: str
    corrected_half: int
    lag: int
    digit: int
    gate: int
    assigned: int


@cache
def driver():
    """Two extra zero slots align the 58-clock and extend the emitted signal."""
    prefix = pair.field(pair.ENTRY[1]+"0011", 16)
    core = rim.phases(rim.DIVIDER, 1835, rim.CLOCK*2)[47][:-153]
    cells = rim.phases(rim.CELL, 293, rim.MODE)
    pads = "".join(counter.slot(0, 5*j) for j in reversed(range(9)))
    plate = cells[2]+cells[51]+core+prefix+pads
    assert len(plate) == 9219
    return plate


def base(d):
    if d not in (0, 1):
        raise ValueError("phase must be 0 or 1")
    return 6980-58*d


@cache
def phase(d):
    base(d)
    states = rim.phases(ROOT, 498, rim.MODE*2)
    return states[(69+58*d) % 116]


@cache
def idle(d):
    """Common prehistory of the bank selector for all input values."""
    states = rim.phases(ROOT, 498, rim.MODE*2)
    trits = [min(int(row[:2], 2), 2) for row in states]
    return tuple(sum(int(trits[(69+58*d+j) % 116] == z) << j
                     for j in range(base(d))) for z in (1, 2))


def board(bits, d, banks):
    src = counter.board(binary(bits))
    suffix = renewal.bank_payload(banks, "")
    suffix = reg.preload(13, 248, suffix)+pair.field(pair.ENTRY[0], 11)
    suffix = reg.preload_columns(idle(d), base(d), suffix)+phase(d)+driver()
    patch = reg.preload(23+5*len(bits), 6+488*len(bits), suffix)
    return Row(patch+src.data, src.start-len(patch), src.left, src.right)


def observe(bits, d, banks, *, edit=False, backend="auto"):
    """All observation locations are fixed by the phase and word lengths."""
    row = board(bits, d, banks)
    t, n = 6+488*len(bits), counter.port(len(bits))
    half_bound = (len(bits)+1)//2
    quarter_bound = (half_bound+1)//2
    first = [(u, u+1-n-9219, 2)
             for u in (t+6543+58*i for i in range(half_bound+1))]
    second = [(u, u+1-n-9717, 2)
              for u in (t+base(d)+116*i for i in range(quarter_bound+1))]
    pin = (t+base(d)+112, t+base(d)+112-n-9860, 1)
    windows = {*first, *second, pin}
    width = len(banks.positive)
    final = schedule(windows, n+10959+3918*width, t+base(d)+880+2839*width,
                     2*width+1, 4)
    windows = sorted(windows)
    engine, data = sample(row, windows, backend, flip=pin[:2] if edit else None)
    raw = dict(zip(windows, data))
    q = next(i for i, key in enumerate(first) if raw[key] != "00")
    lag = next(i for i, key in enumerate(second) if raw[key] != "00")
    digit = int(raw[second[lag]][0] == "0")
    code = read(raw, final, True).count
    if code % 2 != 1:
        raise AssertionError("the bank should return odd code")
    return Report(engine, q, lag, digit, int(raw[pin]), code//2)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("phase", type=int, choices=(0, 1))
    parser.add_argument("banks", help="paired equal-length words POSITIVE,ZERO")
    parser.add_argument("--edit", action="store_true", help="invert the generated threshold bit")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    banks = Banks(*args.banks.split(","))
    report = observe(args.bits, args.phase, banks, edit=args.edit, backend=args.backend)
    print(report)
    q = (args.bits.count("1")+1)//2
    lag, digit = divmod(q+args.phase, 2)
    positive = lag > 0
    answer = banks.positive if positive ^ args.edit else banks.zero
    if report[1:] != (q, lag, digit, int(positive), answer.count("1")):
        raise SystemExit("wrong delay, digit, threshold or count")


if __name__ == "__main__":
    main()
