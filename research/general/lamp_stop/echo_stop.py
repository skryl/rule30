"""Replay the stationary Echo receivers on an ordinary Rule 30 orbit."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse_post as post
from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo as echo
from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo_fork as fork
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def board(count, backend="auto"):
    """A train of count pulses and F, or an endless train for None."""
    if count is None:
        return post.reference()
    if count < 0:
        raise ValueError("expected a nonnegative pulse count")
    h = (count+7)//8
    x = echo.install(h, backend)
    d = 12*(8*h-count)
    if not d:
        return x
    bits = sample(x, [(d, x.start+d, len(x.data))], backend)[1][0]
    return Row(bits, x.start, x.left, x.right)


def start(count):
    """Lower bound for a finite input. This is never used in a detector."""
    if count < 0:
        raise ValueError("expected a nonnegative pulse count")
    return 12*(count % 56)+post.PERIOD*(count//56)


def fires(bits):
    """One snapshot, westernmost site first. Check the two low rays."""
    if len(bits) != 26 or set(bits)-{"0", "1"}:
        raise ValueError("expected 26 cells in physical order")
    word = evolution = int(bits[::-1], 2)
    for _ in range(12):
        evolution ^= (evolution >> 1) | (evolution >> 2)
    return bool((word ^ evolution) & 3)


class Reading(NamedTuple):
    engine: str
    reports: tuple[int, ...]
    breaks: tuple[int, ...]


def observe(row, through, backend="auto", *, site=-795, flip=None):
    """Read both detectors every tick, through the stated horizon inclusive.

    The first clock is checked on a 26-cell snapshot at site..site+25.
    The second uses only the trace at site-1136. Its reports are dated
    when the second bit arrives. No predicted pulse count is supplied.
    """
    if through < 0:
        raise ValueError("expected a nonnegative horizon")
    windows = ((t, i, width) for t in range(through+1)
               for i, width in ((site, 26), (site-1136, 1)))
    engine, words = sample(row, windows, backend, flip=flip)
    reports = tuple(t for t, w in enumerate(words[::2]) if fires(w))
    column = "".join(words[1::2])
    breaks = tuple(t for t in range(post.PERIOD, len(column))
                   if column[t] != column[t-post.PERIOD])
    return Reading(engine, reports, breaks)


def gate(op, through, backend="auto", *, flip=False):
    """Two independent bits generate the deciding gate in the ordinary run.

    An optional one-cell perturbation is diagnostic only.
    """
    return observe(fork.aligned(op), through, backend, site=0,
                   flip=(6, op.rays+749) if flip else None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("--through", type=int, default=10000)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--gate", action="store_true", help="also check all four gates")
    args = parser.parse_args()

    def report(label, observed):
        print(label, observed.engine, "through", args.through,
              "first snapshot hits", observed.reports[:4],
              "first column breaks", observed.breaks[:4])

    for count in (None, args.count):
        report("idle" if count is None else f"{count} pulses",
               observe(board(count, args.backend), args.through, args.backend))
    if args.gate:
        for u in range(2):
            for v in range(2):
                report(f"u={u}, v={v}", gate(fork.Op(u, v, 0, 0), args.through, args.backend))


if __name__ == "__main__":
    main()
