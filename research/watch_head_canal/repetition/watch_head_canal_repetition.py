"""One-error-correcting Canal transmitter. Read raw site zero at every tick."""
import argparse
from dataclasses import dataclass
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE
from research.watch_head.sentry.watch_head_sentry import tick

WALL = "".join(str(col >> 11 & 1) for col in COLUMNS)
APPROACH = 0x63E6E22F16
FRAME = 0x9861
DATA = (44, 45, 46)
LAUNCH, LOCK, PERIOD, LINK = 130, 217, 13, 129
LIMIT = LOCK+11


def install(bits, links, tail="0"):
    """The three bits here are the actual received data, in site order."""
    if len(bits) != 3 or set(bits)-set("01") or links < 0:
        raise ValueError("expected three binary cells and a nonnegative distance")
    header = FRAME | int(bits[::-1], 2) << 2
    code = APPROACH | header << 41
    return Row(f"{code:0{LIMIT}b}"[::-1], 41*links+1, WALL, tail)


def closed():
    """Compute the inductive silent set at the lock phase."""
    words = SAFE
    for phase in range((11+LOCK) % PERIOD):
        words = {tick(x | b << 11, CLOCK >> phase & 1) % 2048
                 for x in words for b in (0, 1)}
    return words


@dataclass(frozen=True)
class Reading:
    data: str
    sites: tuple[int, ...]
    first: int | None
    missing_high: int | None
    arrivals: tuple[int, ...]
    locked: bool


def replay(bits, links=2, *, tail="0", backend="auto", edits=()):
    """Scan without phase information. Check the predicted dates only afterwards."""
    row = install(bits, links, tail)
    d = 41*links
    edits = tuple(edits)
    if any(t < 0 or i <= d+LIMIT for t, i in edits):
        raise ValueError("only changes strictly east of the protected frame")
    end = max(LOCK, LAUNCH+LINK*links+PERIOD)
    times = [LAUNCH+LINK*i for i in range(links+1)]
    windows = {(t, 0, 2) for t in range(end+1)}
    windows.add((0, d+44, 3))
    windows.add((LOCK, d+1, 11))
    windows.update((t, d-41*i, 17) for i, t in enumerate(times))
    windows = sorted(windows)
    name, values = sample(row, windows, backend, flips=edits)
    view = dict(zip(windows, values, strict=True))
    data = view[0, d+44, 3]
    pairs = [view[t, 0, 2] for t in range(end+1)]
    first = next((t for t, pair in enumerate(pairs) if pair == "01"), None)
    miss = next((t for t in range(PERIOD, end+1)
                 if pairs[t][0] != pairs[t-PERIOD][0]), None)
    arrivals = tuple(t for i, t in enumerate(times)
                     if int(view[t, d-41*i, 17][::-1], 2) == PACKET << 1)
    locked = int(view[LOCK, d+1, 11][::-1], 2) in closed()
    send = bits.count("1") >= 2
    if data != bits or first != (times[-1] if send else None):
        raise AssertionError("bad input or first contact")
    if miss != (times[-1]+1 if send else None) or (send and pairs[miss][0] != "0"):
        raise AssertionError("unexpected oscillator trace")
    if arrivals != (tuple(times) if send else ()) or (not send and not locked):
        raise AssertionError("packet or lock disagrees")
    return name, Reading(data, tuple(d+i for i in DATA), first, miss, arrivals,
                         not send and locked)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--links", type=int, default=2)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--tail", default="0")
    args = cli.parse_args()
    for v in range(8):
        print(*replay(f"{v:03b}", args.links, backend=args.backend, tail=args.tail))
