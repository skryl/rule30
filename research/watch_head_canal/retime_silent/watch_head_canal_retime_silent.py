"""Unary packet retiming with controls that preserve both idle orbits."""
import argparse

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.meter_thirteen_cycle.watch_head_canal_meter_thirteen_cycle import RHYTHM
from research.watch_head_canal.meter_thirteen_split.watch_head_canal_meter_thirteen_split import PAIRS
from research.watch_head_canal.retime.watch_head_canal_retime import (
    COLUMNS, PORTS, Run, changes, replay as positive, seed, word,
)

PRESERVING = ("wire", "clear", "late", "mirror")


def replay(data, *, gates=(), n=0, right="0", backend="auto"):
    gates = tuple(gates)
    size = 12+13*n
    if data not in PAIRS or n < 0:
        raise ValueError("expected a two-bit input and nonnegative distance parameter")
    if len(gates) > size or any(g not in PRESERVING for g in gates):
        raise ValueError("expected at most 12+13n silence-preserving controls")
    if data[1] == "1":
        return positive(data, gates=gates, n=n, right=right, backend=backend)

    b = 533*(n+1)
    row = Row(f"{0x28e0000+seed(data):b}"[::-1], b+1,
              "".join(str(c >> 11 & 1) for c in COLUMNS), right)
    controls = tuple((155+129*j+k, b-41*(j+1)-40+i)
                     for j, g in enumerate(gates) for k, i in PORTS[g])
    flips = changes(row, controls)
    last = 1841+1677*n
    windows = [(t, -3, 5) for t in range(last+1)]
    windows.extend((t, d, 1) for t, d in controls)
    windows.sort()
    runner, raw = sample(row, windows, backend, flips=flips)
    cells = dict(zip(windows, raw))
    assert not flips
    assert all(cells[t, d, 1] == "0" for t, d in controls)
    assert all(cells[t, -3, 5][0] == RHYTHM[t % 13] and cells[t, -3, 5][3:] != "01"
               for t in range(last+1))
    return Run(runner, controls, flips, (), (), (), None, None)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n", type=int, default=0, help="12+13n available stages")
    cli.add_argument("--gates", choices=PRESERVING, nargs="*", default=(),
                     help="fixed diagnostic sequence, padded with wire")
    cli.add_argument("--right", default="0")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for pair in PAIRS:
        run = replay(pair, gates=args.gates, n=args.n, right=args.right, backend=args.backend)
        print(word(pair), run.runner, "low assignments", len(run.controls),
              "effective flips", len(run.flips), "arrival bits", "".join(map(str, run.bits)) or "none",
              "first 01", run.fire, "first 1001", run.alarm)
