"""Live arbitrarily delayed contacts on a fixed periodic Rule 30 background.

Each enabled instruction adds the complement of the carry to its
delay. The all-enabled background renews a single input indefinitely.
The ordinary replay makes no edits. The optional diagnostic flips
one generated contact on a separate orbit.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import HEAD, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CODE = (0x3E28F8BA8, 0x3E2F18BA8)
SLOT = tuple(f"{word:034b}"[::-1]+field("00100000") for word in CODE)
WEST = SLOT[1]


def install(bits="", carry=0) -> Row:
    """The first digit is the first instruction. The infinite suffix enables all."""
    if carry not in (0, 1) or set(bits)-{"0", "1"}:
        raise ValueError("expected binary carry and instruction string")
    patch = "".join(SLOT[int(z)] for z in bits)[::-1]+f"{HEAD[carry]:016b}"
    return Row(patch, 1-len(patch), WEST)


def pin(j: int, tick: int):
    """Physical tick and site on the j-th contact ray."""
    if min(j, tick) < 0:
        raise ValueError("expected nonnegative index and tick")
    return tick, tick-33-152*j


def pending(j: int, visit: int):
    """Pending pin (complement of the data) at visit number visit."""
    if visit < 0:
        raise ValueError("negative visit")
    return pin(j, 12*visit+8)


def _sample(row, keys, backend, flips):
    order = sorted(keys)
    machine, raw = sample(row, [(t, site, 1) for t, site in order], backend, flips=flips)
    return machine, dict(zip(order, raw, strict=True))


@dataclass(frozen=True)
class Trace:
    enabled: str
    delays: tuple[int, ...]
    carries: str

    def contact(self, j: int):
        """Terminal contact of an enabled instruction from measured delays."""
        if j < 0 or self.enabled[j] != "1":
            raise ValueError("expected an enabled instruction")
        return pin(j, 96*j+12*self.delays[j]+17)


def read(row: Row, count: int, *, backend="auto", flips=()):
    """Decode pending data, delay and carry from one orbit with a fixed grid.

    Late data changes, if requested, are diagnostic. The data field
    below comes from the terminal visit, before that tick's edits.
    """
    if count < 1:
        raise ValueError("expected a positive sample count")
    keys = []
    for j in range(count):
        for r in range(j+1):
            t = 96*j+12*r
            keys.extend(((t+9, t+9-16-152*j), (t+6, t+6-15-152*j), pin(j, t+8)))
    machine, cells = _sample(row, keys, backend, flips)
    enabled, delays, carries = [], [], []
    for j in range(count):
        for r in range(j+1):
            t = 96*j+12*r
            if cells[t+9, t+9-16-152*j] == "1":
                delays.append(r)
                enabled.append("0" if cells[pin(j, t+8)] == "1" else "1")
                carries.append(cells[t+6, t+6-15-152*j])
                break
        else:
            raise ValueError("missing marker on scheduled grid")
    return machine, Trace("".join(enabled), tuple(delays), "".join(carries))


@dataclass(frozen=True)
class Renewal:
    contact: int
    releases: str
    delays: tuple[int, ...]
    next_pins: str


def renewal(row: Row, j: int, event, count: int, *, trial=False, backend="auto"):
    """Measure the train from a terminal contact into an all-enabled suffix.

    The first release and each later pin are physical cells. Searching
    for each pulse length here only explains the timing. The release
    stream itself needs one fixed sample per slot.
    """
    if j < 0 or count < 1 or event != pin(j, event[0]):
        raise ValueError("expected a terminal pin and a positive sample count")
    keys = [event]
    for k in range(count):
        for r in range(k+2):
            t = event[0]+79+96*k+12*r
            keys.extend((pin(j+1+k, t+17), pin(j+1+k, t+20)))
    machine, cells = _sample(row, keys, backend, [event] if trial else [])
    releases, delays, next_pins = [], [], []
    for k in range(count):
        t = event[0]+79+96*k
        releases.append(cells[pin(j+1+k, t+20)])
        for r in range(k+2):
            if cells[pin(j+1+k, t+12*r+20)] == "1":
                delays.append(r)
                next_pins.append(cells[pin(j+1+k, t+12*r+17)])
                break
        else:
            raise ValueError("missing release on scheduled grid")
    return machine, Renewal(int(cells[event]), "".join(releases),
                            tuple(delays), "".join(next_pins))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="10110001")
    parser.add_argument("--extra", type=int, default=4,
                        help="additional enabled slots before the chosen terminal pin")
    parser.add_argument("--reports", type=int, default=8)
    parser.add_argument("--trial", action="store_true")
    args = parser.parse_args()
    if args.extra < 0:
        parser.error("--extra must be nonnegative")
    j = len(args.bits)+args.extra
    for c in (0, 1):
        row = install(args.bits, c)
        engine, trace = read(row, j+1)
        event = trace.contact(j)
        print("carry", c, engine, trace)
        print("tick, site", event)
        for trial in ([False, True] if args.trial else [False]):
            result = renewal(row, j, event, args.reports, trial=trial)[1]
            print("  flip" if trial else "  run ", result)


if __name__ == "__main__":
    main()
