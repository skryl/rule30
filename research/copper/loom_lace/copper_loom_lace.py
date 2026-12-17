"""Independent spatial addresses for unrestricted Lace comparisons."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.lace.bobbin_lace import verify
from research.compass_queue.flare_drift_meet.compass_queue_flare_drift_meet import contact, date
from research.copper.loom.copper_loom import base, field, station
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import binary


def address(word):
    return int("1"+binary(word)[::-1], 2)


def encode(left, right):
    if len(left) != len(right):
        raise ValueError("expected equal widths")
    return field(station(address(left)), station(address(right)))


@dataclass(frozen=True)
class TestRun:
    backend: str
    through: int
    alarm: int | None
    gate: str
    late: str
    command: int | None


def replay(left, right, backend="auto", *, diagnostic=False):
    row = encode(left, right)
    # Replay horizon uses the common width alone.
    horizon = date(2**(len(left)+1)-1)+11
    used, alarm = first(row, "00", horizon, backend, site=2, vertical=True)
    p = min(address(left), address(right))
    early = 10, base(station(p))+10
    t, z = contact(p)
    _, (gate, late) = sample(row, [(*early, 1), (t, z-1, 8)], backend)
    command = verify(left, right)
    goal = (None, "0", "00111110") if command is None else (date(p), "1", "01101001")
    if (alarm, gate, late) != goal or command is not None and t <= command:
        raise AssertionError((alarm, gate, late, command))
    if diagnostic:
        for flip in (early, (t, z)):
            _, event = first(row, "00", horizon, backend, site=2, vertical=True, flip=flip)
            if event != (date(p) if alarm is None else None):
                raise AssertionError((event, alarm, flip))
    return TestRun(used, horizon, alarm, gate, late, command)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("left")
    p.add_argument("right")
    p.add_argument("--backend", default="auto")
    p.add_argument("--diagnostic", action="store_true")
    args = p.parse_args()
    print(replay(args.left, args.right, args.backend, diagnostic=args.diagnostic))
