"""Stationary clock-break alarm on the 656-ray crystal."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal as crystal
from research.general.lamp_stop import echo_stop
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SITE = -821


def board(i=None, bit=0, backend="auto"):
    """A common 48-tick receiver at the Echo source port."""
    if i is not None and i < 0 or bit not in (0, 1):
        raise ValueError("expected a nonnegative count and a bit")
    row = echo_stop.board(None if i is None else 4*i+bit, backend)
    return Row(crystal.ENTRY[::-1]+row.data, row.start-len(crystal.ENTRY),
               crystal.PERIOD, row.right)


def witness(i, bit):
    """Start of a guaranteed 28-tick hit window for finite inputs."""
    k = (561+48*i-bit+27)//28
    return 444+54*k+48*i+48-bit


def test(word):
    """One snapshot with 98 consecutive physical sites, westernmost first."""
    if len(word) != 98 or set(word)-{"0", "1"}:
        raise ValueError("expected 98 cells")
    x = raw = int(word[::-1], 2)
    for _ in range(48):
        x ^= (x >> 1) | (x >> 2)
    return bool((raw ^ x) & 3)


class Reading(NamedTuple):
    engine: str
    reports: tuple[int, ...]
    data: str


def observe(row, through, backend="auto"):
    """Compare two pairs every tick. Data is the earlier site XOR the later one."""
    if through < 0:
        raise ValueError("expected a nonnegative horizon")
    engine, v = sample(row, ((t, SITE, 50) for t in range(through+49)), backend)
    reports = tuple(t for t in range(through+1) if v[t][:2] != v[t+48][-2:])
    data = "".join(str(int(v[t][0] != v[t+48][-2])) for t in range(through+1))
    return Reading(engine, reports, data)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("groups", type=int, help="number of four-pulse groups")
    parser.add_argument("--through", type=int, default=10000)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for i, b in ((None, 0), (args.groups, 0), (args.groups, 1)):
        v = observe(board(i, b, args.backend), args.through, args.backend)
        label = "idle" if i is None else f"{4*i+b} pulses"
        print(v.engine, label, "first snapshot reports in replay", v.reports[:4])
        if i is not None and i % 7 == 0:
            t = 1571+984*(i//7)
            if t <= args.through:
                print("scheduled bit at", t, v.data[t])


if __name__ == "__main__":
    main()
