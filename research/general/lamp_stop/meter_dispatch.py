"""Independent request streams first select, then execute a Rule 30 program."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import command
from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import WEST
from research.general.lamp_stop.meter_beacon import listen
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

BASE = 0xf8a3e2ea3e28f8a3e28f8a3e2ea3e28f8a3e28
LEFT = 0x196d6000000000000
RIGHT = 0x65b416d05b416d600000000000000000


def selector(a, b):
    """Both writers change their own bits of the same dormant plate."""
    return f"{BASE ^ (LEFT*int(a)) ^ (RIGHT*int(b)):0152b}"


def job(word):
    """An equal-width sequence of digit instructions in execution order."""
    if len(word) % 3:
        raise ValueError("each job consists of three-character instructions")
    return "".join(command(int(word[t]), int(word[t+1]), word[t+2])
                   for t in range(0, len(word), 3))[::-1]


def install(p, q, ops):
    """Nearest slot first. All selectors and jobs are written independently."""
    ops = tuple(ops)
    width = len(ops[0]) if ops else 0
    if any(len(w) != width for w in ops):
        raise ValueError("jobs must have equal widths")
    data = "".join(job(w)+selector(a, b) for a, b, w in
                   zip(binary(p), binary(q), ops, strict=True))
    return Row(data, 21, WEST, job("00."*(width//3))+selector(0, 0))


def edge(ops, k):
    return 20 + (152+800*(len(ops[0])//3))*(k+1)


@dataclass(frozen=True)
class Contact:
    tick: int
    site: int
    value: int


def expected(ops, m, *, divert=False, carry=None):
    """Reference semantics and tap coordinates. Never called by install."""
    if m is None:
        return None, []
    c, pulses = (0, 5) if divert else (1, 4)
    contacts = []
    for k in range(m, -1, -1):
        if k < m:
            tick = 12*pulses+6
            contacts.append(Contact(tick, edge(ops, k)+tick-2, 1-c))
            if carry == k:
                c ^= 1
            pulses += 8
        word = ops[k]
        for t in range(0, len(word), 3):
            a, b, mode = word[t:t+3]
            c, total = divmod(c+int(a)+int(b), 2)
            pulses += 45+total*{"+": 1, "-": -1, ".": 0}[mode]
    return (42+30*pulses+10*c, c), contacts


def verify(p, q, ops, *, fire=None, divert=False, carry=None, backend="auto"):
    """Run one ordinary or diagnostic orbit, then compare with the specification."""
    ops = tuple(ops)
    row = install(p, q, ops)
    if not ops:
        raise ValueError("expected at least one slot")
    if (fire is not None) + divert + (carry is not None) > 1:
        raise ValueError("select at most one intervention")
    m = next((j for j in range(len(p)) if p[j] == q[j] == "1"), None)
    flip = None
    if fire is not None:
        if not 0 <= fire < len(ops) or (m is not None and m <= fire):
            raise ValueError("expected a dormant slot nearer than any release")
        flip, m = (8, edge(ops, fire)-66), fire
    elif divert:
        if m is None:
            raise ValueError("no active slot to divert")
        flip = (12, edge(ops, m)-69)
    hit, pins = expected(ops, m, divert=divert, carry=carry)
    if carry is not None:
        if m is None or not 0 <= carry < m:
            raise ValueError("expected a return through the chosen slot")
        pin = pins[m-1-carry]
        flip = pin.tick, pin.site
    # Inspect the generated NANDs as a diagnostic, independently of the detector.
    if not divert and fire is None:
        for k, (a, b) in enumerate(zip(p, q, strict=True)):
            value = int(a != "1" or b != "1")
            pins.extend((Contact(8, edge(ops, k)-66, value),
                         Contact(12, edge(ops, k)-69, value)))
    pins.sort(key=lambda pin: pin.tick)
    through = 202+30*(8+46*(len(ops[0])//3))*len(ops)
    name, actual, _ = listen(row, through, backend=backend, flip=flip)
    if actual != hit:
        raise AssertionError((actual, hit))
    if pins:
        _, raw = sample(row, [(z.tick, z.site, 1) for z in pins], backend, flip=flip)
        if list(map(int, raw)) != [z.value for z in pins]:
            raise AssertionError((raw, pins))
    return name, actual, flip


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("p")
    p.add_argument("q")
    p.add_argument("ops", nargs="*", help="nearest job first, e.g. 00+ 10- 00.")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--fire", type=int, help="clear the NAND at tick 8 in this slot")
    g.add_argument("--divert", action="store_true", help="raise the selected NAND at tick 12")
    g.add_argument("--carry", type=int, help="change the returning bit in this slot")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    name, hit, flip = verify(a.p, a.q, a.ops or ("",)*len(a.p), fire=a.fire,
                             divert=a.divert, carry=a.carry, backend=a.backend)
    print(name, "first (last tick, carry)", hit, "diagnostic flip", flip)


if __name__ == "__main__":
    main()
