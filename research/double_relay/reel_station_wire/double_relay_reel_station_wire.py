"""Count stationary alarms after changing one generated Rule 30 contact."""
import argparse

from research.double_relay.reel_feed.double_relay_reel_feed import update
from research.double_relay.reel_station.double_relay_reel_station import (ANCHOR, MIDDLE, PERIOD, Visit, _observe,
                                       arm, replay, seed)
from research.general.rule30.rule30 import binary


def wire(abc, stream, turn, *, right="0", backend="auto"):
    """Change site 1 after the tick-12 sample at an actual 101 or 111 visit."""
    if turn not in range(len(binary(stream))):
        raise ValueError("expected an in-range visit")
    row = seed(abc, stream+"0", right, backend)
    visits = []
    for i, h in enumerate(map(int, stream)):
        result = update(abc, h)
        middle, contact = MIDDLE[result[:2]], 1-int(result[0])
        if i == turn:
            if abc not in ("101", "111"):
                raise ValueError("the contact test requires a 101 or 111 visit")
            # The sampled middle and contact precede the change.
            result = str(contact)+result[1:]
        visits.append(Visit(i*PERIOD, abc, abc, middle, contact, result))
        abc = result
    return _observe(row, visits, (turn*PERIOD+12, 1), backend)


def counts(n, following=2, *, right="0", backend="auto"):
    """Run the identical seed normally and with one early or late edit."""
    stream = arm(n, following)
    ordinary = replay("100", stream, right=right, backend=backend)
    early = wire("100", stream, n+1, right=right, backend=backend)
    late = wire("100", stream, n+2, right=right, backend=backend)
    if (ordinary.alarm != tuple(PERIOD*k+ANCHOR for k in range(n+2, len(stream)))
            or early.alarm != (PERIOD*(n+1)+ANCHOR,) or late.alarm):
        raise AssertionError("wrong counts")
    return ordinary, early, late


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of initial low digits")
    parser.add_argument("--following", type=int, default=2, help="visits after both high digits")
    args = parser.parse_args()
    for label, r in zip(("ordinary", "early", "late"), counts(args.n, args.following)):
        first, second = r.visits[args.n+1:args.n+3]
        print(f"{label:8}  {first.actual} → {first.result} → {second.result}  "
              f"alarm starts {r.alarm}")


if __name__ == "__main__":
    main()
