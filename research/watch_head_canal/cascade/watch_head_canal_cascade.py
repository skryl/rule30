"""Five autonomous waits before the usual 41-cell packet takes over."""
import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET
from research.watch_head_canal.meter_thirteen_cycle.watch_head_canal_meter_thirteen_cycle import RHYTHM
from research.watch_head_canal.meter_thirteen_split.watch_head_canal_meter_thirteen_split import PAIRS, PROGRAM, display, sample_time, seed, word
from research.watch_head_canal.retime.watch_head_canal_retime import changes

DELAYED = ((298, 0x5EDB), (700, 0x5EDB), (946, 0x5EDB),
           (1348, 0x947B), (1724, 0x1ADB), (1853, PACKET))


def packed(data, selector):
    if selector not in PAIRS:
        raise ValueError("expected a two-bit selector")
    return (0xF499564A5C100000 | seed(data) | int(selector[0]) << 16
            | int(selector[1] == "0") << 18)


@dataclass(frozen=True)
class Run:
    runner: str
    tapes: tuple[str, ...]
    contact: int
    flips: tuple[tuple[int, int], ...]
    stations: tuple[tuple[int, int], ...]
    up: int | None
    fire: int | None
    alarm: int | None


def replay(data="11", selector="11", *, n=0, right="0", clear=False, backend="auto"):
    if n < 0:
        raise ValueError("expected a nonnegative distance parameter")
    b = 533*(n+1)
    row = Row(f"{packed(data, selector):01623b}"[::-1], b+1,
              "".join(str(c >> 11 & 1) for c in COLUMNS), right)
    flips = changes(row, ((48, b-1),)) if clear else ()
    last = 2764+1677*n
    windows = [(t, -3, 6) for t in range(last+1)]
    windows += [(t, b-3, 16) for t in range(35)]
    windows += [(48, b-1, 1)]
    windows += [(t, b-41*(j+1), 17) for j, (last_j, _) in enumerate(DELAYED)
                for t in range(last_j+1)]
    windows.sort()
    runner, raw = sample(row, windows, backend, flips=flips)
    cells = {(t, d): bits for (t, d, _), bits in zip(windows, raw)}
    # Measurements at the edit tick precede the edit.
    contact = int(cells[48, b-1])
    stations = []
    for j, (last_j, _) in enumerate(DELAYED):
        d = b-41*(j+1)
        for t in range(last_j+1):
            z = cells[t, d]
            if z[:2] == "01":
                stations.append((t, int(z[:0:-1], 2)))
                break
    views = [cells[t, -3] for t in range(last+1)]
    signal = "".join(s[0] for s in views)
    i = signal.find("1001")
    alarm = i+3 if i >= 0 else None
    up = next((t for t in range(8, last+1, 13) if views[t][5] == "1"), None)
    fire = next((t for t, s in enumerate(views) if s[3:5] == "01"), None)
    miss = next((t for t, v in enumerate(signal) if v != RHYTHM[t % 13]), None)
    tapes = []
    for k in range(15):
        tapes.append(display(cells[sample_time(k), b-3], k))
        if not tapes[-1]:
            break

    # The reference program never supplies a bit to the detector or orbit.
    assert tapes == [s for _, s in PROGRAM.states(word(data), 14)]
    assert contact == int(data == selector == "11")
    assert flips == (((48, b-1),) if clear and contact else ())
    assert miss == alarm
    if tapes[-1]:
        assert up is fire is alarm is None
        assert not stations
    else:
        slow = contact and not clear
        start = 142+13*int(data[0])
        ordinary = tuple((start+129*j, PACKET) for j in range(6))
        assert tuple(stations) == (DELAYED if slow else ordinary)
        assert alarm == 1698+1677*n+13*int(data[0])+1053*slow
        assert (up, fire) == (alarm-13, alarm-8)
    return Run(runner, tuple(tapes), contact, flips, tuple(stations), up, fire, alarm)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", choices=PAIRS, default="11", help="the a and b in a1b0")
    cli.add_argument("--selector", choices=PAIRS)
    cli.add_argument("--n", type=int, default=0)
    cli.add_argument("--clear", action="store_true", help="diagnostic low at D−1 on tick 48")
    cli.add_argument("--right", default="0", help="period from D+1624 onward")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for pair in PAIRS if args.selector is None else (args.selector,):
        run = replay(args.data, pair, n=args.n, right=args.right, clear=args.clear,
                     backend=args.backend)
        print(word(args.data), pair, run.runner, "contact", run.contact, "flips", run.flips,
              "stations", " ".join(f"{t}/{z:04X}" for t, z in run.stations) or "none",
              "first 01", run.fire, "first 1001", run.alarm)
