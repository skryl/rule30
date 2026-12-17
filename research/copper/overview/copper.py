"""Raw motion around the Siren delimiter on a compact storage panel.

Reference launches use an empty header and an empty surviving word.
The full source compiler is verified in Lean. This probe uses externally
selected times and positions, so it is not an autonomous detector.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.siren.compass_siren import FLAG, body, encode, launch, lower_word
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample


def edge(word):
    """First unequal rank between ordinary and flagged productions."""
    if not word:
        return 2
    return 1 if word[0] == "1" else 4


def standby(j, survivor, m=0):
    """Equal waiting time in strobes after the two respective completions."""
    if min(j, m) < 0:
        raise ValueError("expected a nonnegative rank and depth")
    k = j+3*len(survivor)
    return (1 << (k+12+m))-launch(j, survivor+FLAG)


@dataclass(frozen=True)
class Flight:
    word: str
    tick: int
    ray: int
    bit: str
    column: str
    pair: str
    west: str


def compact(backend="auto"):
    """Replay all ordinary leading symbol cases and a separate intervention."""
    q = Board(0)
    taps = q.offsets(13)
    delay = standby(0, "")
    # Tick and position are absolute coordinates from the patch 11.
    def tick(word):
        return q.P*(1+body(word)+delay)+1

    windows = set()
    probes = []
    for raw in ("", "0", "1"):
        address = edge(raw)
        r = -taps[address]
        gap = r+taps[12]
        d = -2-r
        for w in (encode(raw), FLAG):
            t = tick(w)
            site = t-2-d//2
            lag = (d+1)//2
            column = [(t+i, site, 1) for i in range(lag+1)]
            pair = (t+d//2, site-1, 2)
            west = [(t+i, t+r-i, 1) for i in range((gap+1)//2)]
            launch_bit = (t, t+r, 1)
            windows.update([*column, pair, *west])
            probes.append((w, r, launch_bit, column, pair, west))

    windows = sorted(windows)
    mode, cells = sample(lower_word(), windows, backend)
    measurements = dict(zip(windows, cells, strict=True))
    flights = []
    for w, r, bit, column, pair, west in probes:
        row = Flight(w, tick(w), r, measurements[bit],
                     "".join(map(measurements.get, column)), measurements[pair],
                     "".join(map(measurements.get, west)))
        marked = w == FLAG
        if (row.bit == "0", row.column[-1] == "1", row.pair == "01") != (marked,)*3:
            raise AssertionError(row)
        if marked and "1" in row.west:
            raise AssertionError("westbound zero path failed")
        flights.append(row)

    # The empty-appendant comparison is the genuine marked-slot case.
    # Flip AFTER the equal-wait sample. Only positive flight times are measured.
    _, _, bit, _, _, west = probes[1]
    _, changed = sample(lower_word(), west[1:], backend, flip=bit[:2])
    if set(changed) != {"1"}:
        raise AssertionError("westward diagnostic signal lost")
    return mode, flights, "".join(changed)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--backend", default="auto")
    mode, flights, changed = compact(args.parse_args().backend)
    print(mode, "compact storage panel, standby", standby(0, ""))
    for row in flights:
        print(row)
    print("separate marked-slot flip, positive times", changed)
