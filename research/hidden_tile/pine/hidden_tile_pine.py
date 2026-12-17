"""Carry a generated result through a list of unmodified raw Queue jobs."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_pivot.compass_bell_crest_pivot import MARKER
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import dock
from research.hidden_tile.overview.hidden_tile import WORDS, _BACK
from research.hidden_tile.mast.hidden_tile_mast import CLOCK, seed, wall
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

PERIOD = 9815
STRIDE = 7156
LIFT = 5492
TONE = "11110010101001101"


def parse(word):
    if not len(binary(word)) % 2:
        raise ValueError("expected a selector and zero or more pairs")
    return int(word[0]), tuple(tuple(map(int, word[i:i+2])) for i in range(1, len(word), 2))


@lru_cache(maxsize=1)
def _clock():
    """Return the common western pair clock used at every release."""
    a, b = CLOCK, 0
    cols = []
    for _ in range(4321):
        cols.append(a)
        a, b = ((a >> 1) | ((a & 1) << 13)) ^ (a | b), a
    pairs = []
    for t in range(4320):
        lo = (cols[4320-t] >> (t % 14)) & 1
        hi = (cols[4319-t] >> (t % 14)) & 1
        pairs.append(str(lo + 2*hi))
    return "".join(pairs) + "3"


@lru_cache(maxsize=2)
def _packet(c):
    """Group the single-step low inverses into one packet and common clock."""
    x = 0
    controls = str(c) + TONE*323
    for i, d in enumerate(reversed(controls)):
        w = 2*i
        cells = bytearray(x.to_bytes((w+7)//8, "little"))
        pair = int(d)
        for k, byte in enumerate(cells):
            cells[k], pair = _BACK[pair][byte]
        x = ((int.from_bytes(cells, "little") % (1 << w)) << 2) | (int(d) << 1)
    word = f"{x:0{2*LIFT}b}"
    z = int(word[::-1], 2)
    pairs = []
    for _ in range(LIFT):
        pairs.append(str(z & 3))
        z ^= (z >> 1) | (z >> 2)
    return "".join(pairs), word


def _stage(data, c, b):
    mouth = _inverse(data, 2, "11") + "1"
    low = _inverse(mouth, 4321, _clock())
    field = f"{wall(4321):04321b}"[::-1]
    queue = f"{seed(False, False, b):01665b}"[::-1]
    clock, packet = _packet(c)
    return _inverse(low + field + queue, LIFT, clock) + packet


@lru_cache(maxsize=3)
def _load(jobs, short):
    n = 80 + 10797*len(jobs)
    data = "10"*16 if short else dock(n, 0, 1)
    for c, b in reversed(jobs):
        data = _stage(data, c, b)
    if not short and len(data)+1 != 22925+3091170*len(jobs):
        raise AssertionError(("wrong extent", len(data)+1))
    return data


def load(word, short=False):
    s, jobs = parse(word)
    data = _load(jobs, short)
    j = STRIDE*len(jobs) if short else 854+115126*len(jobs)
    return Row(data+str(s), j-len(data), "01", WORDS[0])


@lru_cache(maxsize=2)
def profile(s):
    """Predict the exposed eastern strip using the single-bit input only."""
    z, w = s, 1
    for d in TONE*323:
        w += z.bit_length() == w
        z = ((z << 2) ^ (z | (z << 1)) ^ int(d)) % (1 << w)
    if w < 2675:
        raise AssertionError("short profile")
    return f"{z % (1 << 2675):02675b}"[::-1]


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    states: str
    flips: tuple[tuple[int, int], ...]
    full: bool
    first: int | None


def replay(word, backend="auto", veto=None, short=False):
    s, jobs = parse(word)
    if veto is not None:
        index, kind = veto
        if not 0 <= index < len(jobs) or not jobs[index][1] or kind not in ("writer", "child"):
            raise ValueError("select an occupied writer or generated child")
    row = load(word, short)
    start = row.start+len(row.data)-1
    states = str(s)
    windows = [(0, start, 1)]
    expected = [states]
    flips = ()
    for i, (c, b) in enumerate(jobs):
        j = start - i*STRIDE
        t = i*PERIOD + LIFT
        h = j - STRIDE - 1
        windows += [(t, h, 4340), (t+6, h+72, 1)]
        expected += [f"{seed(False, False, b):01665b}"[::-1]+profile(s ^ c), str(b)]
        if b and veto != (i, "writer"):
            windows.append((t+790, h+849, 1))
            expected.append("0")
        if veto is not None and veto[0] == i:
            flips = ((t+6, h+72),) if veto[1] == "writer" else ((t+790, h+849),)
            b = 0
        s = (s ^ c) & b
        states += str(s)
        windows.append((t+4323, h+1, 1))
        expected.append(str(s))
    machine, values = sample(row, windows, backend, flips=flips)
    for w, want, observed in zip(windows, expected, values):
        if want != observed:
            k = next(k for k, (a, b) in enumerate(zip(want, observed)) if a != b)
            raise AssertionError(("incorrect physical bit", w[0], w[1]+k, want[k], observed[k]))
    hit = None
    if not short:
        date = 5529+744011*len(jobs)
        _, hit = first(row, MARKER, date+12, backend, site=-14, flips=flips)
        if hit != (date if s else None):
            raise AssertionError(("wrong first alarm", hit, date, s))
        if not s:
            lock = sample(row, [(date+12, -32, 19)], backend, flips=flips)[1][0]
            if lock != "10"*9+"1":
                raise AssertionError(("missing lock", lock))
    return Result(machine, len(row.data), states, flips, not short, hit)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="10101")
    p.add_argument("--backend", default="auto")
    p.add_argument("--short", action="store_true", help="omit distant alarm, replay just the live gates")
    p.add_argument("--veto", nargs=2, metavar=("INDEX", "CONTACT"))
    args = p.parse_args()
    if args.veto:
        args.veto = (int(args.veto[0]), args.veto[1])
    print(replay(**vars(args)))
