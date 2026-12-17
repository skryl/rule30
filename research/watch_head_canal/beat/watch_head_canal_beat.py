"""One physical tick per cyclic tag command on Grid Series tapes."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_grid_series import compass_bell_crest_grid_series as series
from research.general.orbits.orbits import rewind, sample
from research.general.rule30.rule30 import Row

SHUT = "1"*27+"0100"


def medium():
    a, b = 767, 0
    result = ""
    for _ in range(139):
        a, b = ((a >> 1) | ((a & 1) << 11)) ^ (a | b), a
        if not result:
            start = (a, b)
        result += str(a & 1)
    if start != (a, b):
        raise AssertionError("bad western period")
    return result[:138]


WALL = medium()


def ask(i):
    return 15+129*i if i else 51


def cutoff(i):
    return 129*i-15 if i else 21


@lru_cache(maxsize=6)
def west(limit, backend="auto"):
    if limit < 0 or limit % 36 != 21:
        raise ValueError("expected a nonnegative deadline congruent to 21 mod 36")
    drive = "0"*limit+SHUT
    width = 1+46*(len(drive)//4)
    terminal = "1"+WALL*((width+137)//138)
    return rewind(drive, terminal, width, backend)


def install(limit, pins, backend="auto"):
    strip = west(limit, backend)
    bits = bytearray(b"0"*(1+max(pins, default=-1)))
    for v in pins:
        if v < 0:
            raise ValueError("negative position")
        bits[v] = 49
    return Row(strip+bits.decode("ascii"), 1-len(strip), WALL)


def encode(w, backend="auto"):
    h, bound, slots = series.read(w)
    return install(cutoff(series.port(h, bound)),
                   [ask(series.port(h, m)) for m in slots], backend)


@dataclass(frozen=True)
class Report:
    engine: str
    source: int | None
    first: int | None
    visits: int
    through: int


def replay(h, n, mask, *, backend="auto", extra=72):
    if extra < 0:
        raise ValueError("negative command count")
    tape = series.seed(h, n, mask)
    row = encode(tape, backend)
    last = ask(series.port(h, 2**h-1))+extra
    engine, trace = sample(row, ((t, 0, 3) for t in range(last+1)), backend)
    first = next((t for t, cells in enumerate(trace) if cells.startswith("01")), None)
    mark, visits = None, 0
    for t, (v, _) in enumerate(series.pace.heads(tape, last+1)):
        if t % 36 != series.pace.MARK:
            continue
        visits += 1
        if trace[t-1] != "00"+v or trace[t][:2] != "0"+v:
            raise AssertionError((t, v, trace[t-1:t+1]))
        if v == "1":
            mark = t
            break
    index = next((i for i, x in enumerate(mask[:n]) if x == "1"), None)
    expected = None if index is None else series.command(h, index)
    if first != expected or mark != expected:
        raise AssertionError((mark, first, expected))
    return Report(engine, mark, first, visits, last)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("mask")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--extra", type=int, default=72)
    print(replay(**vars(parser.parse_args())))
