"""Replay a generated Chime packet travelling back to stationary site 0.

All times under 'tick' are physical ticks on the unmodified initial row.
The receiver's reference time is the first phase-zero beat at that site.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import first, sample
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, lay
from research.watch_head_canal.chime.watch_head_canal_chime import NEGATIVE, POSITIVE


class Transit(NamedTuple):
    tick: int
    site: int
    receiver_phase: int
    predicted_break: int


def signature(n):
    """The entire finite condition from site -5 through 41*n+16."""
    if n < 0:
        raise ValueError("nonnegative station index required")
    road = "".join(str(COLUMNS[i % 533] >> 11 & 1) for i in range(41*n+5, -1, -1))
    return road + f"{PACKET:016b}"[::-1]


def replay(n=10, *, backend="auto", suffix=0):
    """Verify the travelling signature and check site zero on every tick."""
    if n < 0 or suffix < 0:
        raise ValueError("nonnegative station count and suffix required")
    # The output of Chime is proved for its original suffix. Arbitrary
    # higher cells only become free at the moment the packet is formed.
    row = lay(n, POSITIVE)
    arrival = 1168+129*n
    windows = [(1168+129*k, -5, 41*(n-k)+22) for k in range(n+1)]
    name, rows = sample(row, windows, backend)
    if suffix:
        from research.general.rule30.rule30 import Row
        phase11 = "".join(str(x >> 11 & 1) for x in COLUMNS)
        data = f"{PACKET | (suffix << 16):b}"[::-1]
        sent = Row(data, 41*n+1, phase11)
        _, rows = sample(sent, [(t-1168, i, w) for t, i, w in windows], backend)
        if first(sent, "0010", 129*n+1, backend, site=-3)[1] != 129*n+1:
            raise AssertionError("suffix changed receiver timing")
    path = []
    for (tick, _, width), bits in zip(windows, rows, strict=True):
        remaining = (width-22)//41
        phase = (tick+n) % 13
        if bits != signature(remaining) or phase != (11+remaining) % 13:
            raise AssertionError(("corridor", tick, remaining))
        path.append(Transit(tick, 41*remaining, phase, tick+129*remaining+1))
    if first(row, "0010", arrival+1, backend, site=-3)[1] != arrival+1:
        raise AssertionError("first spatial report")
    if first(row, "000", arrival+1, backend, vertical=True)[1] != arrival+1:
        raise AssertionError("first missing high")
    if first(lay(n, NEGATIVE), "000", arrival+1, backend, vertical=True)[1] is not None:
        raise AssertionError("negative control")
    return name, path


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stations", nargs="?", type=int, default=10)
    parser.add_argument("--suffix", type=lambda x: int(x, 0), default=0,
                        help="test a separate packet copy with this higher field at launch")
    args = parser.parse_args()
    runner, route = replay(args.stations, suffix=args.suffix)
    print(runner, " | ".join(Transit._fields))
    for event in route:
        print(" | ".join(str(x) for x in event))
