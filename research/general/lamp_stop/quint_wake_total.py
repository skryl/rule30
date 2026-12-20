"""Carry a generated three-input sum into a whole second Rule 30 addition."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.lamp_stop import quint_wake as wake
from research.general.lamp_stop import quint_wake_meet as meet
from research.general.lamp_stop import quint_wake_ripple as ripple
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def seed(m, b, c, d):
    """The arrival phase is the number of high input cells."""
    return wake._literal(m, 0x20000000002000800200001000000, 36, b, c, d)


@lru_cache(maxsize=8)
def western(m, a, z):
    """Prepare a fixed projection and two summands, independently of the triple."""
    contact = meet.layout(m).contact
    digits = ripple.digits(a, z)
    ticks = contact+1440+sum(ripple.TICKS[p] for p in digits)
    radius = 480+780*len(digits)+5*ticks+60
    width = radius+5-contact
    payload = ripple.tape(a, z)
    tail_width = width-3600
    tail = ripple.field(-1675-tail_width, tail_width-len(payload))+payload
    feed = "".join(meet._edge(t, -3595+t) for t in range(1440))
    switched = ripple.inverse(tail, feed)
    shared = ripple.field(-23, 23)+wake.PATCH[0][0][:5]
    command = wake.bits(int(shared[::-1], 2) ^ meet.PLATE[10], 28)
    plate = switched+ripple.field(-3595, 3600-28)+command
    drive = "".join(meet._edge(i, i-contact+5) for i in range(contact-5))+"30303"
    gap = ripple.field(5-contact, 60*(m+39)+contact-5)
    return -radius, ripple.inverse(plate, drive)+gap


def load(b, c, d, a, z, m=19):
    start, tape = western(m, a, z)
    return wake.rail(start, tape+seed(m+39, b, c, d).data)


def windows(a, z, m=19):
    j = 60*(m+1)
    contact = meet.layout(m).contact
    yield 6840, j+75, 1
    yield 6840, j+314, 1
    yield contact+110, 40, 1
    yield contact+1440, -405, 1
    for t, j, width in ripple.windows(a, z):
        yield t+contact+1440, j-480, width


def run(b, c, d, a, z, m=19, *, edit=False, backend="auto"):
    """Return sum, carry, later copy, outgoing carry input, and final binary sum."""
    change = (meet.layout(m).contact+110, 40) if edit else None
    name, raw = sample(load(b, c, d, a, z, m), windows(a, z, m), backend, flip=change)
    return name, tuple(map(int, raw[:4])), "".join(reversed(raw[4:]))


def panel(b, c, d, a, z, m=19):
    """The very same row with the initial western detector preparation."""
    digits = ripple.digits(a, z)
    n = 15*(m+47)+208*len(digits)+1-sum(ripple.TICKS[p]//180 for p in digits)
    arrival = 180*(16*(m+47)+208*len(digits)+1)
    offset = 480+780*len(digits)+60*n
    row = load(b, c, d, a, z, m)
    shifted = Row(row.data, row.start+offset, row.left, row.right)
    change = meet.layout(m).contact+110, offset+40
    ports = [(t, j+offset, width) for t, j, width in windows(a, z, m)]
    return meet.close(shifted, arrival), arrival, change, ports


def sensor(b, c, d, a, z, m=19, *, edit=False, backend="auto"):
    """Read all raw ports and scan the detector continuously, including the edit."""
    row, arrival, change, ports = panel(b, c, d, a, z, m)
    control = change if edit else None
    _, raw = sample(row, ports, backend, flip=control)
    engine, end = first(row, meet.WORD, arrival+424, backend, vertical=True, flip=control)
    return engine, tuple(map(int, raw[:4])), "".join(reversed(raw[4:])), end


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("triple", nargs="?", default="111")
    cli.add_argument("a", nargs="?", default="1011")
    cli.add_argument("z", nargs="?", default="0100")
    cli.add_argument("--compare", action="store_true", help="also run a one-cell intervention")
    cli.add_argument("--alarm", action="store_true", help="attach the stationary receiver")
    args = cli.parse_args()
    if len(args.triple) != 3 or set(args.triple)-{"0", "1"}:
        cli.error("provide three binary digits")
    for edit in ([False, True] if args.compare else [False]):
        runner = sensor if args.alarm else run
        engine, regs, answer, *tail = runner(*map(int, args.triple), args.a, args.z, edit=edit)
        print(engine, "single-cell edit" if edit else "ordinary orbit")
        print("launch sum", regs[0], "carry", regs[1], "copy", regs[2])
        print(args.a, "+", args.z, "+", regs[3], "=", answer)
        if args.alarm:
            arrival = 180*(16*66+208*len(args.a)+1)
            end = tail[0]
            print("site 0", meet.WORD, f"at {end-10}..{end}" if end else
                  f"absent through {arrival+424}")


if __name__ == "__main__":
    main()
