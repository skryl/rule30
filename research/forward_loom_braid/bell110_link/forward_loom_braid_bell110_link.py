"""Two physical samples of a regenerating Refrain queue on a shared Rule 30 receiver."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import (
    LAUNCH, OUTWARD, PATCH, RECEIVE, SEND, _block, load, preload, stock, word,
)
from research.forward_loom_braid.bell110_east.forward_loom_braid_bell110_east import (
    ARRIVAL, COMMAND, DATE, PERIOD, SENSOR, SIGN, WORD, _stock, hits, mux,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.refrain.watch_head_canal_refrain import FLAG, TAPS, commands, seed

TERMINAL = 1938
ROOT = 13
ALARM = 21479
COPY = tuple(ROOT+2878+j for j in TAPS[5:])
FLIPS = {"copy"+str(k): (2878, j) for k, j in enumerate(COPY)}
FLIPS.update({"arrival": (20130, 8), "pin": (20134, 10)})


def _receive(plate, backend):
    y = preload(plate+word(PATCH, 29), 640, (0,), backend)
    y = load(LAUNCH, y+"0"*1280, backend)
    y = _block(y, OUTWARD, 28, 18, backend)
    return _block(y, RECEIVE, 31, 22, backend)


def _lap(target, command, backend):
    y = _block(target, SEND, 26, 17, backend)
    y = _block(y, command, 13, 7, backend)
    if y[-2:] != "00":
        raise AssertionError("bad command edge")
    rim, plate = _stock()
    return _receive(preload(y[:-2], DATE, rim, backend)+plate, backend)


@lru_cache(maxsize=4)
def controls(backend="auto"):
    """The same western data are used on both inputs, including the quiet release."""
    plate = "".join(str(stock(73+i)) for i in range(-2300, -29))
    park = _receive(plate, backend)
    return _lap(_lap(park, TERMINAL, backend), COMMAND, backend)


def board(a, backend="auto"):
    y = controls(backend)
    return Row(y+"000000001"+"0"*ROOT+word(seed(a), 41), -9-len(y))


@dataclass(frozen=True)
class Reading:
    backend: str
    first_taps: str
    read_taps: str
    child_taps: str
    triples: tuple[str, ...]
    arrival: str
    literal: str
    gates: tuple[int, ...]
    alarm: int | None
    starts_checked: int


def replay(a, *, flip=None, backend="auto"):
    """Sample the actual source, both receiver passes, and both all-tick alarms.

    The optional edit is applied immediately after its tick has been sampled.
    The simulation covers all starts through tick 22,000.
    """
    if flip is not None and (not a or flip not in FLIPS):
        raise ValueError("use a named intervention on the positive run")
    row = board(a, backend)
    limit = 22000
    qs = [(t, -890, 19) for t in range(limit+len(WORD))]
    for t in (170, 182, 2878):
        qs.append((t, ROOT+t, 41))
    for k in range(2):
        t = PERIOD*k
        qs.extend([(t, -9, 9), (t+ARRIVAL-4, 8, 5), (t+ARRIVAL, -7, 20),
                   (t+ARRIVAL+7, 0, 8), (t+PERIOD, -9, 9)])
    qs.sort()
    name, data = sample(row, qs, backend, flip=FLIPS.get(flip))
    obs = dict(zip(qs, data))

    def taps(t, indices):
        return "".join(obs[t, ROOT+t, 41][i] for i in indices)

    first = taps(170, TAPS[1:5])
    read = taps(182, TAPS[1:5])
    child = taps(2878, TAPS[5:])
    if a and (first, read, taps(182, TAPS[5:]), child) != (FLAG, FLAG, "1001", FLAG):
        raise AssertionError(("source", first, read, child))
    if a and commands()[:4] != ((0, "1"), (170, "0110"), (182, "110"), (2878, "100110")):
        raise AssertionError("inconsistent source calendar")
    triples, gates = [], []
    for k, command in enumerate((COMMAND, TERMINAL)):
        t = PERIOD*k
        face = obs[t+ARRIVAL, -7, 20]
        if obs[t, -9, 9] != "000000001" or face[:15] != word(command, 13)+"01":
            raise AssertionError(("command", k, face))
        abc = face[15:18]
        if k and flip == "pin":
            abc = abc[:2]+str(1-int(abc[2]))
        fire = mux(abc)
        gate = int(obs[t+ARRIVAL+7, 0, 8][::-1], 2)
        returned = obs[t+PERIOD, -9, 9]
        expected = (255 if fire else 95) if k else 176
        contact = ("000000000" if fire else "000011011") if k else "000000001"
        if gate != expected or returned != contact or (not k and fire):
            raise AssertionError(("gate", k, gate, returned, abc))
        triples.append(abc)
        gates.append(gate)
    arrival = obs[20130, 8, 5]
    literal = obs[20134, -7, 20][-4:]
    if a and not flip and (arrival, literal) != ("11001", FLAG):
        raise AssertionError(("arrival", arrival, literal))
    vertical = hits("".join(obs[t, -890, 19][SENSOR+890] for t in range(limit+len(WORD))))
    spatial = tuple(t for t in range(limit+1) if obs[t, -890, 19] == SIGN)
    expected = (ALARM,) if a and not flip else ()
    if vertical != expected or spatial != expected:
        raise AssertionError((vertical, spatial, expected))
    return Reading(name, first, read, child, tuple(triples), arrival, literal, tuple(gates),
                   spatial[0] if spatial else None, limit+1)


def check_data(backend="auto"):
    """Verify the terminal detector and physical cones against the Lean constants."""
    windows = {
        "plate": (1005, -9044, 8226), "prior": (10055, -24, 30),
        "leg1": (10055, 6, 10089), "half": (10079, 0, 10071),
        "inter": (20130, 2, 18), "leg2": (20134, 6, 10),
    }
    file = REPO_ROOT.joinpath("Rule30")/"ForwardLoomBraidBell110LinkNumbers.lean"
    numbers = file.read_text().splitlines()
    for a in (0, 1):
        q = sorted(windows.values())
        obs = dict(zip(q, sample(board(a, backend), q, backend)[1]))
        for key, w in windows.items():
            line = next(line for line in numbers if line.startswith("def "+key+" "))
            packed = re.findall("0x([0-9a-f]+)", line)
            if int(packed[0 if a else -1], 16) != int(obs[w][::-1], 2):
                raise AssertionError((key, a))
    q = [(PERIOD+9174, -2788, 1911), (PERIOD+ARRIVAL, -1907, 1913)]
    q.extend((PERIOD+i, SENSOR, 1) for i in range(11084))
    q.sort()
    obs = dict(zip(q, sample(board(1, backend), q, backend)[1]))
    data = {"crestStop": obs[PERIOD+9174, -2788, 1911],
            "returnStop": obs[PERIOD+ARRIVAL, -1907, 1913],
            "traceStop": "".join(obs[PERIOD+i, SENSOR, 1] for i in range(11084))}
    text = file.with_name("ForwardLoomBraidBell110LinkData.lean").read_text()
    if dict(re.findall(r"def (\w+) : Nat := 0x([a-f0-9]+)", text)) != {
        key: f"{int(bits[::-1], 2):x}" for key, bits in data.items()
    }:
        raise AssertionError("terminal detector data mismatch")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("a", type=int, choices=(0, 1))
    p.add_argument("--flip", choices=FLIPS)
    p.add_argument("--check-data", action="store_true")
    args = p.parse_args()
    if args.check_data:
        check_data()
    print(replay(args.a, flip=args.flip))


if __name__ == "__main__":
    main()
