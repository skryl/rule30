"""Let the corrected delay decide which fresh word Rule 30 counts next."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rearm as reg
from research.general.lamp_stop import carrier29_rim as rim
from research.general.lamp_stop import carrier29_rim_adjust as adjust
from research.general.lamp_stop import carrier29_rim_return as renewal
from research.general.lamp_stop.carrier29_twist import Banks, read, schedule
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Report(NamedTuple):
    engine: str
    adjusted: int
    pin: int
    counts: tuple[int, ...]


@cache
def idle():
    """The new clock runs at phase 1 through the whole initial wait."""
    return tuple(sum(int(rim.MODE[(i+1) % 58] == q) << i for i in range(5567))
                 for q in "12")


def board(bits, enable, banks, follow=()):
    """One adjustable threshold instruction, then any number of positive tests."""
    row = counter.board(binary(bits))
    suffix = ""
    for bank in reversed(follow):
        suffix = renewal.setup(bank, suffix)
    suffix = renewal.bank_payload(banks, suffix)
    suffix = reg.preload(4, 373, suffix)+pair.field(pair.USE, 0)
    suffix = reg.preload_columns(idle(), 5567, suffix)+adjust.field(enable)
    patch = reg.preload(23+5*len(bits), 6+488*len(bits), suffix)
    return Row(patch+row.data, row.start-len(patch), row.left, row.right)


def observe(bits, enable, banks, follow=(), *, edit=False, backend="auto"):
    """Record the old magnitude, the control cell and every new count."""
    row = board(bits, enable, banks, follow)
    n, t = counter.port(len(bits)), 6+488*len(bits)
    dates = [t+5567+58*k for k in range((len(bits)+1)//2+1)]
    magnitude = [(s, s+1-n-7789, 2) for s in dates]
    pin = (t+5789, t+5789-n-8066, 1)
    windows = {*magnitude, pin}
    bound = len(banks.positive)
    t += 6572+2839*bound
    n += 9184+3918*bound
    ports = []
    for bank in follow:
        ports.append(schedule(windows, n, t, 2*bound+1, 4))
        bound = len(bank.positive)
        t += 4893+2839*bound
        n += 6816+3918*bound
    ports.append(schedule(windows, n, t, 2*bound+1, 4))
    windows = sorted(windows)
    engine, data = sample(row, windows, backend, flip=pin[:2] if edit else None)
    raw = dict(zip(windows, data))
    q = next(i for i, key in enumerate(magnitude) if raw[key] != "00")
    result = 2*q+int(raw[magnitude[q]][0] == "0")
    codes = [read(raw, port, True).count for port in ports]
    if any(k % 2 == 0 for k in codes):
        raise AssertionError("expected odd register code")
    return Report(engine, result, int(raw[pin]), tuple(k//2 for k in codes))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("enable", type=int, choices=(0, 1))
    parser.add_argument("banks", help="two words BELOW,AT_OR_ABOVE")
    parser.add_argument("follow", nargs="*", help="pairs POSITIVE,ZERO for later steps")
    parser.add_argument("--edit", action="store_true", help="invert the first decision")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    banks = Banks(*args.banks.split(","))
    follow = tuple(Banks(*line.split(",")) for line in args.follow)
    report = observe(args.bits, args.enable, banks, follow, edit=args.edit, backend=args.backend)
    print(report)
    k = args.bits.count("1")
    pin = k+args.enable < 2
    counts = [(banks.positive if pin ^ args.edit else banks.zero).count("1")]
    for bank in follow:
        counts.append((bank.positive if counts[-1] else bank.zero).count("1"))
    if report[1:] != (k+args.enable*(k % 2), int(pin), tuple(counts)):
        raise SystemExit("wrong branch or tally")


if __name__ == "__main__":
    main()
