"""A period-101 oscillator and a five-cell snapshot of an Oak result."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from subprocess import PIPE, Popen
from tempfile import TemporaryFile

from research.compass.overview.compass import stock
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import bits
from research.hidden_tile.ash.hidden_tile_ash import _put
from research.hidden_tile.cedar.hidden_tile_cedar import _stage, profile
from research.hidden_tile.oak.hidden_tile_oak import DRIVE, LEFT, PERIOD, delay
from research.hidden_tile.spruce.hidden_tile_spruce import band
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row, binary
from research.two.five_rearm.two_five_rearm import compile_program
from research.watch_head.fork.watch_head_fork import undo

PATTERN = "00100"


def script(word):
    return tuple(c for b in binary(word) for c in ("10", "10" if b == "0" else "01")) + ("10",)


def finish(n):
    return PERIOD*n+12965


def count(n):
    t = finish(n)
    k = (7*t+80)//6
    return k+(17*(-8630-10*t)-k) % 101


def center(n):
    return 8720+6*count(n)


def date(n):
    return finish(n)+55+41*count(n)


def _wall(width):
    stock_word = "".join(str(stock(i-width, 63)) for i in range(101))
    return (stock_word*(1+width//101))[:width-18] + f"{24507:018b}"[::-1]


@lru_cache(maxsize=4)
def lower(cards, backend="auto"):
    if not cards or any(c not in {"00", "01", "10", "11"} for c in cards):
        raise ValueError("expected one or more two-bit cards")
    n = len(cards)-1
    data = _wall(center(n)-n*PERIOD-21660)
    for i, card in enumerate(reversed(cards)):
        if i:
            data = compile_program([DRIVE], data, backend)
            data = _put(_put(data, 0, backend), 1, backend)
        data = _stage(data, 0)[3*12958:]
        data = undo(7, data, "0003030", backend)+bits(card)
    if len(data) != center(n):
        raise AssertionError(("wrong physical span", len(data), center(n)))
    return data


def install(cards, selector=0, backend="auto"):
    if selector not in (0, 1):
        raise ValueError("expected a binary selector")
    return Row(lower(tuple(cards), backend)+str(int(selector))+"1", 0, left=LEFT)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    selectors: str
    writers: str
    returns: str
    flips: tuple[tuple[int, int], ...]
    sampled: int
    first_break: int | None
    first_word: int | None
    witness: int


def _trace(row, end, backend, flips):
    if backend == "python":
        from research.general.channel.channel import observe
        yield from observe(row, [(t, 0, 5) for t in range(end+1)], flips=flips)
        return
    # Supply orbit_fast with the whole autonomous cone. Stream long traces
    # instead of keeping millions of Python triples and samples in memory.
    args = [EXE, backend]
    for tick, x in flips:
        if tick < end and -end <= x-tick and x+tick < end+5:
            args.extend(("--flip", str(tick), str(x-tick+end)))
    with TemporaryFile("w+", encoding="ascii") as queries:
        queries.write(cone(row, -end, end+5)+"\n")
        queries.writelines(f"{t} {end-t} 5\n" for t in range(end+1))
        queries.seek(0)
        with Popen(args, stdin=queries, stdout=PIPE, text=True) as proc:
            if proc.stdout.readline().strip() != backend:
                raise RuntimeError("unexpected trace backend")
            for _ in range(end+1):
                raw = proc.stdout.readline().strip()
                if len(raw) != 5:
                    raise RuntimeError("incomplete trace")
                yield raw
            if proc.wait():
                raise RuntimeError("orbit_fast failed")


def replay(cards, selector=0, backend="auto", veto=None, through=None):
    """Check all raw launches and the complete stationary trace to a given tick."""
    n = len(cards)-1
    if veto is not None and (not 0 <= veto[0] <= n or veto[1] not in ("writer", "child")):
        raise ValueError("expected one in-range writer or child index")
    row = install(cards, selector, backend)
    s, start = int(selector), center(n)
    windows, expected, flips = [], [], ()
    selectors, writers, returns = "", "", ""
    for i, card in enumerate(cards):
        p = PERIOD*i
        selectors += str(s)
        windows += [(p, start-14, 15), (p, start+1, 1)]
        expected += [bits(card)+str(s), "1"]
        b = int(card[s])
        writers += str(b)
        t, h = p+8642, start-8696
        windows += [(p+7, start-7, 1), (t, h, 4340), (t, h+730, 12),
                    (t, h+738, 1), (t+1, h+743, 1)]
        expected += [str(b), profile(b), band(5+2*b, 6), str(b), "1"]
        if veto and veto[0] == i:
            if not b:
                raise ValueError("select an occupied writer or generated child")
            flips = ((t, h+738) if veto[1] == "writer" else (t+98, h+831),)
        if not b:
            windows += [(t+6, h+736, 12), (t+7, h+749, 1)]
            expected += [band(8, 6), "1"]
        if b and veto != (i, "writer"):
            windows.append((t+98, h+821, 19))
            expected.append(band(56, 9))
        windows.append((t+98, h+831, 1))
        expected.append(str(int(b and veto != (i, "writer"))))
        s = int(b and (not veto or veto[0] != i))
        returns += str(s)
        windows.append((finish(i), start-8695, 1))
        expected.append(str(s))
    w = 16 if s else 4
    windows += [(finish(n), start-8695-18, 18), (finish(n), start-8695, w)]
    expected += [f"{24507:018b}"[::-1], f"{0xba07:016b}"[::-1] if s else "0100"]
    edge = start-8695
    if s:
        windows.append((finish(n)+55, edge-31, 25))
        expected.append(f"{20123965:025b}"[::-1])
    else:
        windows.append((finish(n)+54, edge-26, 5))
        expected.append("10001")
    name, values = sample(row, windows, backend, flips=flips)
    for w, want, obs in zip(windows, expected, values, strict=True):
        if obs != want:
            u = next(m for m, (a, b) in enumerate(zip(want, obs)) if a != b)
            raise AssertionError(("incorrect physical bit", w, w[1]+u, want[u], obs[u]))
    end = date(n) if through is None else through
    if end < 0:
        raise ValueError("expected a nonnegative trace length")
    clock = tuple("".join(str(stock(j-95+t*10)) for j in range(5)) for t in range(101))
    first, word, hit = None, None, False
    old = [None]*101
    for t, w in enumerate(_trace(row, end, name, flips)):
        i = t % 101
        if t >= 101 and first is None and old[i] != w[0]:
            first = t
        old[i] = w[0]
        if w == PATTERN and word is None:
            word = t
        if (t < finish(n) or not s) and w != clock[i]:
            raise AssertionError(("unexpected deviation before arrival", t))
        if t == date(n):
            hit = w == PATTERN
    if word != (date(n)-40 if s and end >= date(n)-40 else None):
        raise AssertionError(("unexpected first word", word))
    if first != (date(n)-18 if s and end >= date(n)-18 else None):
        raise AssertionError(("unexpected clock break", first))
    if s and end >= date(n) and not hit:
        raise AssertionError("missing western marker")
    return Result(name, len(row.data), selectors, writers, returns, flips,
                  end+1, first, word, date(n))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--delay", type=int)
    group.add_argument("--word")
    p.add_argument("--selector", type=int, default=0)
    p.add_argument("--through", type=int)
    p.add_argument("--veto", nargs=2, metavar=("INDEX", "CONTACT"))
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    cards = script(args.word) if args.word is not None else delay(args.delay)
    change = (int(args.veto[0]), args.veto[1]) if args.veto else None
    print(replay(cards, args.selector, args.backend, change, args.through))
