"""A two-input cyclic tag program and a fixed site-2 heartbeat.

The installer never runs the tag trajectory. It uses one candidate date
per first bit and an ordinary launch of both bits. The source trajectory
below is a separate cross-check of the literal evolving Rule 30 cells.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
import subprocess

from research.general.branches.branch import INVERSE_EXE, restore
from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_focus.compass_queue_flare_focus import KEYS, LEFT, raw_origin, tap, upper
from research.compass.tally.compass_tally import evolve
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.near.watch_head_canal_near import deadline, near_pin


PROGRAM = Program(("1", "01", ""))
SEED = raw_origin(PROGRAM)
AGE = 3238
HEARTBEAT = "01111011111"


def calibrate():
    """One common origin sets the four taps high on empty launches only."""
    age = 0
    for i in range(4):
        j = 3*i
        start = age+launch(j, "0")
        unit = 2 << j
        values = [upper(SEED, j+2, start+unit*m) & 1 for m in range(4)]
        age += unit*next(m for m in range(4) if not (values[m] or values[(m+1) % 4]))
    return age


@dataclass(frozen=True)
class Board:
    row: Row
    opening: int
    pin: int
    ray: int
    backend: str


def _input(word):
    if len(binary(word)) != 2:
        raise ValueError("exactly two bits required")
    return int(word[0])


@lru_cache(maxsize=8)
def install(word, backend="auto"):
    a = _input(word)
    rank = 3*(2+a)+2
    ticks = SEED.period*((1 << (rank-2))-launch(0, word[0]+"0"))
    pin = near_pin(ticks)
    ray = tap(SEED, rank)
    top = upper(SEED, rank, AGE+launch(0, word))
    wall = "".join(bit(37+i-(pin-17)) for i in range(9+ticks, pin-17))
    target = wall+f"{KEYS[1]:017b}"[::-1]
    drive = []
    x = top
    for _ in range(ticks):
        drive.append(x & 3)
        x = evolve(x, 1)
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        name, data = "python", restore(ticks, target, drive)
    else:
        border = "".join(map(str, drive))
        result = subprocess.run([INVERSE_EXE, backend], text=True, capture_output=True,
                                check=True, input=f"{ticks}\n{border}\n{target}\n")
        name, data = result.stdout.splitlines()
        if len(data) != len(target) or backend not in ("auto", name):
            raise AssertionError("invalid inverse scan")
    return Board(Row(data+f"{top:0{SEED.right-ray}b}"[::-1], 9, LEFT), ticks, pin, ray, name)


@dataclass(frozen=True)
class Launch:
    index: int
    tape: str
    tick: int
    site: int
    empty: int


def launches(word, board):
    """Legal visits through the calibrated command, including later live visits."""
    start = launch(0, word)
    for i, (_, v) in enumerate(PROGRAM.states(word, 2+_input(word))):
        t = SEED.period*(launch(3*i, v)-start)
        site = board.pin-board.opening+tap(SEED, 3*i+2)-board.ray+t
        yield Launch(i, v, t, site, int(not v))


@dataclass(frozen=True)
class Record:
    backend: str
    width: int
    visits: tuple[Launch, ...]
    opening: int
    pin: int
    high: bool
    first_triple: int | None
    first_loss: int | None
    first_0011: int | None
    checked_through: int


def replay(word, backend="auto", *, diagnostic=False):
    """Observe every raw tick. A diagnostic flips just the key's input after sampling."""
    board = install(word, backend)
    t, pin = board.opening, board.pin
    due = deadline(t)
    end = due+22
    key = (t, pin-17, 18)
    visits = tuple(v for v in launches(word, board) if v.tick <= (t if diagnostic else end))
    cells = [(v.tick, v.site, 1) for v in visits]
    windows = [(s, -2, 6) for s in range(end+1)]
    query = sorted(windows+cells+[key])
    name, rows = sample(board.row, query, backend, flip=(t, pin) if diagnostic else None)
    values = dict(zip(query, rows, strict=True))
    if int(values[key][:-1][::-1], 2) != KEYS[1]:
        raise AssertionError("missing active-high key")
    for v, window in zip(visits, cells, strict=True):
        if int(values[window]) != v.empty:
            raise AssertionError(("wrong raw empty tap", v))
    high = bool(int(values[key][-1])) ^ diagnostic
    stripe = [values[w] for w in windows]
    clock = "".join(r[4] for r in stripe)
    loss = first_break(clock)
    pair = clock.find("00")
    triple = next((u for u, r in enumerate(stripe) if r[3:] == "000"), None)
    spatial = next((u for u, r in enumerate(stripe) if r[:4] == "0011"), None)
    expected = (due-1, due, due+1, due-1) if high else (None, None, None, -1)
    if (triple, loss, spatial, pair) != expected:
        raise AssertionError(("alarm order", triple, loss, spatial, pair, expected))
    n = loss if high else end+1
    if any(clock[i] != HEARTBEAT[i % 11] for i in range(n)):
        raise AssertionError("earlier phase error")
    return Record(name, len(board.row.data), visits, t, pin, high, triple, loss, spatial, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
