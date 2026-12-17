"""A clock-free empty-queue detector on site -535 of the Pent relay."""
from argparse import ArgumentParser

from research.double_relay.port.double_relay_port import PERIOD, install, intervention, launch
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.beat.double_tape_pent_beat import SITE
from research.double_tape_pent.column.double_tape_pent_column import Trace
from research.general.orbits.orbits import sample


def observe(part, *, flip=None, backend="auto"):
    """Return every sample through the last complete pass, starting at tick 0."""
    if flip is not None and not 0 <= flip[0] < part.end:
        raise ValueError("edit outside the observed passes")
    windows = ((t, SITE, 1) for t in range(part.end))
    return Trace("".join(sample(part.row, windows, backend, flip=flip)[1]))


def trial(count, bit=0, *, cycle=None, backend="auto"):
    """Run the common setup and the rotation (01, empty, 11).

    With cycle=k reverse one written bit, after k full six-step cycles
    from the live input. Only cycle zero edits the setup itself.
    """
    flip = None
    if cycle is not None:
        _natural(cycle)
        if bit != 0:
            raise ValueError("the cycle experiment starts on the live input")
        flip = intervention(1+6*cycle)
    return observe(launch(count, bit, 1, backend=backend), flip=flip, backend=backend)


def different(a, b):
    """Return every disagreement between two equally long raw traces."""
    return [i for i, (x, y) in enumerate(zip(a.bits, b.bits, strict=True)) if x != y]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cycle", type=int, default=1, help="complete six-step cycles before the edit")
    args = parser.parse_args()
    _natural(args.cycle)
    count = 6*args.cycle+5
    base, halt = (observe(install(count, q, 1)) for q in (1, 2))
    live, short = (trial(count, b) for b in (0, 1))
    edited = trial(count, cycle=args.cycle)
    print("Sampled site", SITE, "from 0 through", PERIOD*count-1)
    print("Direct inputs 1 and 01", base.alarms(), halt.alarms())
    print("Setup pin 0 and 1", live.alarms(), short.alarms())
    print("Changed cell (tick, site)", intervention(1+6*args.cycle))
    print("All differences from the live column", different(live, edited))
    print("Alarm completions after the edit", edited.alarms())
