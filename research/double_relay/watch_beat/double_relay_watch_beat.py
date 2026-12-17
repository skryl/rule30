"""Recover an ordinary Watch input from a single stream of site-2 observations."""
import argparse

from research.double_relay.watch.double_relay_watch import _natural
from research.double_relay.watch_column.double_relay_watch_column import install, replay


def first_break(samples):
    """Time of the first missing high, with no alignment or phase information.

    None means no difference in this prefix. A rising first difference
    contradicts the hypothesis on this family, so reject that stream.
    """
    history = [None]*11
    for t, bit in enumerate(samples):
        if bit not in ("0", "1", 0, 1):
            raise ValueError("expected binary samples")
        old = history[t % 11]
        if old is not None and old != int(bit):
            if not old:
                raise ValueError("unexpected rising first difference")
            return t
        history[t % 11] = int(bit)
    return None


def decode(t):
    """Invert the canonical unedited first-break date on its exact domain."""
    t = _natural(t)
    for r, base in enumerate((314, 237, 160)):
        k, remainder = divmod(t-base, 55)
        y = 3*k+r-14
        if remainder == 0 and y >= 0 and y % 2 == 0:
            return 0, y
    raise ValueError("no ordinary halting input for this tick")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", choices=("pc", "sign", "pin"))
    args = parser.parse_args()
    trace = replay(install(args.x, args.y), edit=args.edit)
    tick = first_break(trace.column)
    print("initial period", trace.column[:11])
    if tick is None:
        print("no change through tick", len(trace.column)-1)
    else:
        print("last 12 samples", trace.column[tick-11:tick+1])
        print("missing high at", tick)
        if not args.edit:
            print("recovered", decode(tick))
