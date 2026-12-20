"""Carry a generated three-input sum into a whole second Rule 30 addition."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.lamp_stop import quint_wake as wake
from research.general.lamp_stop import quint_wake_meet as meet
from research.general.lamp_stop import quint_wake_ripple as ripple
from research.general.orbits.orbits import sample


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


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("triple", nargs="?", default="111")
    cli.add_argument("a", nargs="?", default="1011")
    cli.add_argument("z", nargs="?", default="0100")
    cli.add_argument("--compare", action="store_true", help="also run a one-cell intervention")
    args = cli.parse_args()
    if len(args.triple) != 3 or set(args.triple)-{"0", "1"}:
        cli.error("provide three binary digits")
    for edit in ([False, True] if args.compare else [False]):
        engine, regs, answer = run(*map(int, args.triple), args.a, args.z, edit=edit)
        print(engine, "single-cell edit" if edit else "ordinary orbit")
        print("launch sum", regs[0], "carry", regs[1], "copy", regs[2])
        print(args.a, "+", args.z, "+", regs[3], "=", answer)


if __name__ == "__main__":
    main()
