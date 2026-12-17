"""A stationary two-entry alarm selected by the arriving population pulse."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run

from research.hidden_tile.overview.hidden_tile import WORDS, _BACK
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, HEADER, PIN
from research.hidden_tile.difference.hidden_tile_difference import END, MARKER, stop
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

WORDS_AT_CONTACT = ((65843, 66901), (33589, 233207))


def target(a, b):
    return "10"+f"{WORDS_AT_CONTACT[a][b]:018b}"[::-1]


def _python(ticks, a, b):
    width = 20+3*ticks
    z = int(target(a, b), 2)
    cells = bytearray((z & 255, (z >> 8) & 255, 0xa0 | (z >> 16)))
    cells += bytearray([0xaa]) * max(0, (width+7)//8-3)
    for t in reversed(range(ticks)):
        pair = CLOCK[t % 17] & 3
        for i, c in enumerate(cells):
            cells[i], pair = _BACK[pair][c]
    return "".join(f"{b:08b}" for b in reversed(cells))[-width:]


@lru_cache(maxsize=8)
def stripe(ticks, a, b):
    if not PIN.is_file():
        return _python(ticks, a, b)
    clock = "".join(str(c & 3) for c in CLOCK)
    return run([PIN, "--load"], input=f"{ticks} {clock} {target(a,b)}\n", text=True,
               capture_output=True, check=True).stdout.strip()


def encode(w, k, a, b):
    t = stop(len(binary(w)), k)
    data = "".join(BLOCKS[int(c)] for c in reversed(w))
    patch = stripe(t, a, b)+END+WORDS[0]*(51*k)+data+HEADER
    return Row(patch, -4*t-34, "01", WORDS[0])


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    stop: int
    contact: tuple[int, int, int] | None
    alarm: int | None
    redirected: int | None


def replay(w, k, a, b, backend="auto"):
    r = encode(w, k, a, b)
    t = stop(len(w), k)
    machine, alarm = first(r, MARKER, t+48, backend, site=-11)
    h = w.count("1")
    contact = None
    if h < k:
        if alarm != 1224+7140*len(w)+1326*h:
            raise AssertionError(("early", alarm))
    else:
        _, values = sample(r, [(t, -23, 1), (t, -26, 1), (t, -9, 1),
                               (t+32, -32, 29)], backend)
        contact = tuple(int(c) for c in values[:3])
        if contact != (a, b, int(h > k)):
            raise AssertionError(("bad contact", contact))
        if (a, b)[h > k]:
            if alarm is None or not t <= alarm < t+32:
                raise AssertionError(("bad date", alarm))
        elif alarm is not None or values[3] != "10"*14+"1":
            raise AssertionError(("not locked", alarm, values))
    redirected = None
    if h >= k and (a, b) == (0, 1):
        _, redirected = first(r, MARKER, t+48, backend, site=-11, flip=(t, -9))
        if (redirected is not None) != (h == k):
            raise AssertionError(("bad selector change", redirected))
        if h > k:
            pin = sample(r, [(t+32, -32, 29)], backend, flip=(t, -9))[1][0]
            if pin != "10"*14+"1":
                raise AssertionError("missing changed pin")
    return Result(machine, len(r.data), t, contact, alarm, redirected)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    parser.add_argument("k", type=int)
    for arg in "ab":
        parser.add_argument(arg, type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
