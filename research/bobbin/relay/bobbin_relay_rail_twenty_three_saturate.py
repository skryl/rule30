"""A physical countdown with an independent mod-four register and data bit.

The unrestricted runner samples one untouched Rule 30 orbit. The optional
trial makes a second run with just the generated zero contact inverted.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


GATE = "11011010010110001"
PLATE = field(GATE)
BEAT = field("1")


def code(q: int, b: int):
    if q not in range(4) or b not in (0, 1):
        raise ValueError("expected a two-bit phase and a single data bit")
    return 2 + 4*q + 16*(b ^ int(q == 3))


def install(count: int, q: int, b: int, *, west="0") -> Row:
    """A literal patch with a freely chosen periodic western continuation."""
    if count < 0 or not west or set(west)-set("01"):
        raise ValueError("expected a nonnegative count and a binary western period")
    data = f"{code(q, b):05b}" + PLATE[::-1] + BEAT[::-1]*count + f"{HEAD[1]:016b}"
    return Row(data, 1-len(data), west)


@dataclass(frozen=True)
class Visit:
    tick: int
    phase: int
    data: int
    contact: int
    pins: str


@dataclass(frozen=True)
class Trial:
    visits: list[Visit]
    tick: int
    site: int
    value: int


def observe(row: Row, n: int, visits: int, *, start=0, backend="auto", flip=None):
    """Sample n through n+4 in ray order with n at the first report pin.

    Stop decoding at the first observed zero contact. A trial, if requested,
    flips that contact at the specified visit immediately after sampling it.
    """
    if visits < 1 or start < 0 or (flip is not None and not 0 <= flip < visits):
        raise ValueError("expected a nonempty sampling interval and a valid flip index")
    windows = []
    for j in range(visits):
        t = start + 204 + 12*j
        windows.extend(((t, t-n-4, 5), (t+6, t+6-n-1, 1), (t+9, t+9-n-1, 2)))
    windows.append((t+12, t+12-n-4, 5))
    change = windows[3*flip+1][:2] if flip is not None else None
    engine, bits = sample(row, windows, backend, flip=change)
    run = []
    for j in range(visits):
        z, high, pins = bits[3*j:3*j+3]
        t = windows[3*j][0]
        if z[-2:] != "10":
            raise ValueError("the two guard bits changed before a zero contact")
        q = int(z[1:3], 2)
        b = int(z[0]) ^ int(q == 3)
        run.append(Visit(t, q, b, int(high), pins[::-1]))
        if high == "1":
            return engine, Trial(run, t+12, t+12-n-4, int(bits[3*j+3][0]))
    raise ValueError("no zero contact within the sampled interval")


def run(count: int, q: int, b: int, *, backend="auto", trial=False, west="0"):
    row = install(count, q, b, west=west)
    return observe(row, 308+20*count, count+1, backend=backend, flip=count if trial else None)


def arithmetic(ops, q: int, b: int, carry=0, *, west="0") -> Row:
    """Install a literal adder program followed by the same five-bit register."""
    if carry not in (0, 1) or not west or set(west)-set("01"):
        raise ValueError("expected a single carry bit and a binary western period")
    ops = tuple(ops)
    if any(len(row) != 3 for row in ops):
        raise ValueError("expected pairs of bits with an operation")
    terms = encode(*zip(*ops, strict=True)) if ops else ""
    data = f"{code(q, b):05b}" + PLATE[::-1] + terms[::-1] + f"{HEAD[carry]:016b}"
    return Row(data, 1-len(data), west)


def execute(ops, q: int, b: int, carry=0, *, west="0", backend="auto", trial=False):
    """Requires every debit in the prefix to be legal.

    The number of sampled windows is fixed by program length. The first
    contact on this orbit chooses the response and diagnostic location.
    """
    ops = tuple(ops)
    k = len(ops)
    row = arithmetic(ops, q, b, carry, west=west)
    r = observe(row, 308+800*k, k+1, start=540*k, backend=backend)
    if trial:
        return observe(row, 308+800*k, k+1, start=540*k, backend=backend,
                       flip=len(r[1].visits)-1)
    return r


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("count", type=int, nargs="?", default=9)
    mode.add_argument("--digits", nargs="+", help="legal adder prefix such as 10+ 01+ 10-")
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    parser.add_argument("--phase", type=int, default=3, choices=range(4))
    parser.add_argument("--bit", type=int, default=0, choices=(0, 1))
    parser.add_argument("--trial", action="store_true")
    args = parser.parse_args()
    if args.digits:
        runner = execute
        params = (args.digits, args.phase, args.bit, args.carry)
        width = 313+800*len(args.digits)
    else:
        runner = run
        params = (args.count, args.phase, args.bit)
        width = 313+20*args.count
    engine, ordinary = runner(*params)
    print(f"{engine}   patch {width}   both exteriors zero")
    print("tick   phase   data   zero at +6   pins at +9")
    for r in ordinary.visits:
        print(f"{r.tick:4} {r.phase:7} {r.data:6} {r.contact:12} {r.pins:>12}")
    print(f"tick {ordinary.tick}   site {ordinary.site}   data output {ordinary.value}")
    if args.trial:
        _, alt = runner(*params, trial=True)
        print(f"diagnostic flip at tick {alt.tick-6}   data output {alt.value}")


if __name__ == "__main__":
    main()
