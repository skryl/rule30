"""Send k or k rounded up to even through a common period-58 divider."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rearm as reg
from research.general.lamp_stop import carrier29_rim as rim
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Reading(NamedTuple):
    engine: str
    count: int
    first: rim.Event | None


@cache
def field(enable):
    """West to east. The command selects only the 328-site entry of the new plate."""
    if enable not in (0, 1):
        raise ValueError("use 0 or 1 for the command")
    prefix = pair.field(pair.ENTRY[enable]+"0011", 6)
    # Drop the old 010 header. Match the rephased divider to the new 4-zero prefix.
    core = rim.phases(rim.DIVIDER, 1835, rim.CLOCK*2)[37][:-153]
    cells = rim.phases(rim.CELL, 293, rim.MODE)
    plate = cells[50]+cells[41]+core+prefix
    pads = "".join(counter.slot(0, 5*j) for j in reversed(range(7)))
    assert len(plate) == 2784
    return plate+pads


def distance(t):
    guard = 3*((t+57+84)//85)
    return guard+1+(136+43*t+139*guard) % 140


@cache
def program(width, enable, stationary):
    """The starting word is absent from this function."""
    t = 6+488*width
    m = distance(t) if stationary else 0
    track = (rim.west(1)*((m+57)//58))[:293*m][::-1]
    patch = reg.preload(23+5*width, t, track+field(enable))
    return patch, rim.west((1+9*m-t) % 58) if stationary else "0"


def board(bits, enable, stationary=False):
    src = counter.board(binary(bits))
    patch, west = program(len(bits), enable, stationary)
    return Row(patch+src.data, 2 if stationary else src.start-len(patch), west, src.right)


def predict(bits, enable, extra=0):
    """Reference calculator. Never used to set up the board or observation windows."""
    k = bits.count("1")+extra
    result = k+enable*(k % 2)
    high, low = divmod(result, 2)
    t = 6+488*len(bits)
    m = distance(t)
    base = t+5567+223*m+58*high
    j = (base+71)//70
    return result, rim.Event(base+223*j, 70*j-base-2, 1 ^ low ^ ((m+j) % 2))


def observe(bits, enable, *, stationary=False, index=None, backend="auto"):
    """A moving pair for magnitude and an optional stationary first signal."""
    row = board(bits, enable, stationary)
    t, n = 6+488*len(bits), counter.port(len(bits))+7789
    shift = n+293*distance(t)+1 if stationary else 0
    dates = [t+5567+58*i for i in range((len(bits)+1)//2+1)]
    samples = [(s, shift+s+1-n, 2) for s in dates]
    windows = list(samples)
    if stationary:
        end = dates[-1]+223*distance(t)
        end += 223*((end+71)//70)
        windows.extend(p for s in range(end+1) for p in ((s, -376, 83), (s, -69, 71)))
        windows.sort()
    edit = None
    if index is not None:
        date, pos = counter.event(bits, index)
        edit = date, pos+shift
    engine, raw = sample(row, windows, backend, flip=edit)
    event = None
    if stationary:
        pairs = []
        for i, key in enumerate(samples):
            # One moving sample amid two fixed windows on this tick.
            j = 2*key[0]
            while windows[j+i] != key:
                j += 1
            pairs.append(raw.pop(j))
        event = rim.first(raw[::2], raw[1::2], False)
    else:
        pairs = raw
    q = next(i for i, p in enumerate(pairs) if p != "00")
    return Reading(engine, 2*q+int(pairs[q][0] == "0"), event)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("enable", type=int, choices=[0, 1])
    parser.add_argument("--stationary", action="store_true")
    parser.add_argument("--index", type=int, help="raise a generated zero in this input slot")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    got = observe(args.bits, args.enable, stationary=args.stationary,
                  index=args.index, backend=args.backend)
    print(got)
    expected, event = predict(args.bits, args.enable, int(args.index is not None))
    if got.count != expected or (args.stationary and got.first != event):
        raise SystemExit("incorrect controlled divider")


if __name__ == "__main__":
    main()
