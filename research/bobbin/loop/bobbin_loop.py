"""A six-site Rule 30 return and a last-bit test in the five-rule FIFO."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.orbit.bobbin_orbit import (
    EXE, INVERSE_EXE, P, X, Y, Z, RULES, SPATIAL, START, PERIOD,
    Row, packet, preload, sample, sweep, tape,
)

K = "00101"
BOOT = PERIOD+64013
CONTACT = 2562
ACTIVE = (2557, 2569, 2568, 2573, 2566)
LOCAL = (2554, 2558, 2560, 2555, CONTACT)
EDGE = 133560


def flush(r: int) -> tuple[str, ...]:
    """Replay the entire stop branch, one command at a time from phase four."""
    if r < 0:
        raise ValueError("negative record count")
    n = r+1
    stages = (Y*r+K+P, Y*n+"0"+Z, Y*n+X+"0", X*n+Y, X*n+"0", X*n, "0"*n)
    word, count = stages[0], 0
    for expected, phase in zip(stages, (4, 4, 0, 1, 1, 2, 2)):
        assert word == expected and (count+4) % 5 == phase
        for _ in expected:
            assert word
            word = word[1:] + (RULES[(count+4) % 5] if word[0] == "1" else "")
            count += 1
    assert not word and count == 31*n+23
    return stages+("",)


@dataclass(frozen=True)
class Read:
    active: str
    recent: str
    older: tuple[str, ...]
    fifo: str


def decode(suffix: str, backend: str = "auto") -> Read:
    """Read a single row from site 2554 through the last eastern one."""
    if not suffix or set(suffix)-set("01") or suffix[-1] != "1":
        raise ValueError("expected a binary suffix ending at the eastern one")
    k, rem = divmod(2554+len(suffix)-1-EDGE, PERIOD)
    if k < 0 or rem:
        raise ValueError("unexpected endpoint")
    active = "".join(suffix[j-2554] for j in ACTIVE)
    recent = suffix[4:9] if active == P else "".join(suffix[j-2554] for j in LOCAL)
    older = []
    for i in range(k):
        lag = PERIOD*(k-i)-303
        slot = suffix[2426+lag-2554:]
        older.append(preload(slot, lag, (0,), backend)[:5])
    line = "".join(w for w in older if w == Y)+recent+active
    return Read(active, recent, tuple(older), line)


@lru_cache(maxsize=4)
def _background(rounds: int, backend: str) -> Row:
    """Prepare the common cone once. The input bit is still absent."""
    west = tape("N"*(rounds+3), backend)
    base = Row(west+packet(0), -len(west))
    # The detector begins at START. At the right, only zeros follow the edge.
    first = START-(PERIOD*rounds+6489)
    _, (cells,) = sample(base, [(BOOT, first, EDGE-first)], backend)
    assert cells[2563-first] == "0" and cells[-1] == "1"
    return Row(cells, first)


def initial(rounds: int, bit: int, backend: str = "auto") -> Row:
    """Insert one literal source bit into the prepared finite cone."""
    if rounds < 1 or bit not in (0, 1):
        raise ValueError("use positive rounds and a single input bit")
    if backend == "auto" and not (EXE.is_file() and INVERSE_EXE.is_file()):
        raise RuntimeError("run make orbit_fast preload_fast for the full replay")
    row = _background(rounds, backend)
    i = 2563-row.start
    return Row(row.data[:i]+str(int(bit))+row.data[i+1:], row.start)


@dataclass(frozen=True)
class Trial:
    windows: tuple[str, ...]
    markers: tuple[str, ...]
    changes: str
    alarms: tuple[int, ...]
    selected: Read


def replay(rounds: int = 4, bit: int = 0, *, flip: tuple[int, int] | None = None,
           observe: int | None = None, backend: str = "auto") -> Trial:
    """Execute Rule 30. Report the changed site after any optional diagnostic."""
    row = initial(rounds, bit, backend)
    if flip is not None and not 0 <= flip[0] <= PERIOD*(rounds-1)+6488:
        raise ValueError("diagnostic outside the observed interval")
    # Terminal states are reported by the detector. The full queue reader
    # applies through the selected P contact, and on every ordinary live turn.
    limit = 0 if bit else rounds-1
    if flip is not None:
        t, j = flip
        if t % (3*PERIOD) == 1 and j == CONTACT:
            limit = min(limit, t//PERIOD)
        else:
            limit = min(limit, (t-2)//PERIOD)
    k = limit if observe is None else observe
    if not 0 <= k <= limit:
        raise ValueError("read a live turn or the P contact selecting a stop")
    points = []
    for i in range(rounds):
        t = PERIOD*i
        points += [(t, 2558, 6), (t+1, 2558, 7), (t+6489, START, len(SPATIAL))]
        if i == k:
            points += [(t+1, 2554, EDGE+t-2554+2)]
    points.sort()
    _, data = sample(row, points, backend, flip=flip)
    samples = dict(zip(points, data))

    def read(t: int, j: int, size: int) -> str:
        bits = samples[t, j, size]
        if flip is not None and flip[0] == t and j <= flip[1] < j+size:
            i = flip[1]-j
            bits = bits[:i]+str(1-int(bits[i]))+bits[i+1:]
        return bits

    windows, markers, alarms = [], [], []
    for i in range(rounds):
        t = PERIOD*i
        windows.append(read(t, 2558, 6))
        markers.append(read(t+1, 2558, 7)[:5])
        if read(t+6489, START, len(SPATIAL)) == SPATIAL:
            alarms.append(t+6489)
    suffix = read(PERIOD*k+1, 2554, EDGE+PERIOD*k-2554+2)
    assert suffix[-2:] == "10"
    selected = decode(suffix[:-1], backend)
    if bit == 0 and (flip is None or flip[0] > k*PERIOD+1):
        w = Y+P
        for _ in range(k):
            w, phase = sweep(w)
            assert phase == 4
        assert selected.fifo == w
    return Trial(tuple(windows), tuple(markers), read(1, 2558, 7)[4:],
                 tuple(alarms), selected)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--flip", type=int, nargs=2, metavar=("TICK", "SITE"))
    parser.add_argument("--observe", type=int)
    args = parser.parse_args()
    flip = None if args.flip is None else tuple(args.flip)
    result = replay(args.rounds, args.bit, flip=flip, observe=args.observe)
    print("Six cells", *result.windows)
    print("Markers a tick later", *result.markers)
    print("Sites 2562 through 2564 after one tick", result.changes)
    print("Selected readout", result.selected)
    print("Sampled alarms", result.alarms)


if __name__ == "__main__":
    main()
