"""Compare the raw receiver and later head under a one-cell change at a chosen tick."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.bobbin.pin.bobbin_pin import (
    BIRTH, DUE, OPEN, PIN, PROBE, RATE, TRIGGER, initial, launch, point, step, walk,
)

HEAD = 4722432
LOCK = TRIGGER + 42


@dataclass(frozen=True)
class Replay:
    changed: int
    site: int
    contact: int
    head: int


def replay(t: int) -> Replay:
    """Modify one bit and run the 34-cell moving sector to each raw observation."""
    if not BIRTH <= t <= HEAD:
        raise ValueError("choose a tick from birth through the scheduled head")
    x = walk(initial(1, 1), OPEN)
    x = step(x)
    if t <= TRIGGER:
        y = walk(x, t - BIRTH) ^ PROBE
        z = walk(y, TRIGGER - t)
        contact = z & 1
        head = walk(z, HEAD - TRIGGER)
    else:
        z = walk(x, TRIGGER - BIRTH)
        contact = z & 1
        y = walk(z, t - TRIGGER) ^ PROBE
        head = walk(y, HEAD - t)
    return Replay(t, point(t, PIN), contact, int(bool(head & PROBE)))


def reserve(i: int, past_end: bool = False) -> int:
    """Physical launch time minus the bound for the final rank being tested."""
    t, q = launch(1, 1, i)
    rank = i + len(q.bits) + int(past_end)
    return t - (LOCK + (RATE << rank) + 30)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tick", nargs="?", type=int, default=BIRTH + 1)
    args = parser.parse_args()
    if not BIRTH <= args.tick <= HEAD:
        parser.error(f"tick must be in [{BIRTH}, {HEAD}]")
    result = replay(args.tick)
    print("Changed tick", result.changed, "at physical site", result.site)
    print("Raw receiver input at tick", TRIGGER, "is", result.contact)
    print("Raw phase-three head at tick", HEAD, "is", result.head)
    print("All-tick conclusion in Lean", "01 at tick " + str(DUE) if args.tick == BIRTH else "no 01")


if __name__ == "__main__":
    main()
