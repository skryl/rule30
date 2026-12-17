"""Two live slots, individual raw child contacts and a fixed period-101 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.compass.four_signed.compass_four_signed import inverse
from research.hidden_tile.cedar.hidden_tile_cedar import profile
from research.hidden_tile.elm.hidden_tile_elm import PATTERN, _trace, _wall
from research.hidden_tile.oak.hidden_tile_oak import LEFT
from research.hidden_tile.spruce.hidden_tile_spruce import band
from research.hidden_tile.yew.hidden_tile_yew import _panel
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map

HEADER = 0x13410E3475
ENCODE = (0, 1, 2, 4)
UNPACK = (0, 1, 2, 0, 3)
HELD = (3, 1, 2, 4)
RESULT = ((2, 3, 4, 1), (4, 0, 2, 3))
LEAD = ((135567, 132818, 383169, 369237, 434214, 220359, 271663, 132818),
        (284738, 440031, 456300, 240552, 482990, 341973, 438428, 341973))
KEY = (131413, 131157)


def _word(q, width):
    return f"{q:0{width}b}"[::-1]


def _map(table):
    return tuple(codes(compile_map(table)))


@dataclass(frozen=True)
class Job:
    before: tuple[int, ...]
    after: tuple[int, ...]
    datum: int

    def __post_init__(self):
        if (len(self.before) != 4 or len(self.after) != 5 or self.datum not in (0, 1) or
                any(k not in range(4) for k in self.before+self.after)):
            raise ValueError("expected a four-slot input map, a five-slot output map and one bit")

    def commands(self):
        first = _map(tuple(ENCODE[self.before[i]] for i in UNPACK))
        last = _map(tuple(ENCODE[i] for i in self.after))
        return first+LEAD[self.datum]+(KEY[self.datum], 140453, 140453, 140453)+last


def push(b):
    return Job((0, 3, 0, 3), (0, 2, 0, 3, 1), int(b))


KEEP = Job((0, 1, 2, 3), (1, 1, 2, 3, 0), 1)
BOTH = (0, 0, 0, 1)


def wait_for(word, n=0):
    if len(binary(word)) != 2 or n < 0:
        raise ValueError("expected two bits and a nonnegative number of retention jobs")
    return tuple(push(b) for b in word)+(KEEP,)*n


def finish(n):
    return 416*n+13100


def count(n):
    t = finish(n)
    k = (7*t+80)//6
    return k+(17*(-8630-10*t)-k) % 101


def center(n):
    return 192*n+61+8720+6*count(n)


def date(n):
    return finish(n)+55+41*count(n)


@lru_cache(maxsize=16)
def lower(jobs, test, backend="auto"):
    if len(test) != 4 or any(b not in (0, 1) for b in test):
        raise ValueError("expected a Boolean test on four slots")
    n = len(jobs)
    width = 608*n+196
    terminal = _panel("01", _wall(center(n)-width-21660), backend)
    high = 0
    for job in jobs:
        for command in job.commands():
            high = _evolve((high << 19) | command, 13)
    for command in _map(tuple(2*test[i] for i in UNPACK)):
        high = _evolve((high << 19) | command, 13)
    high = _evolve((high << 6) | 20, 5)
    target = terminal+_word(high, width)
    if len(target) != center(n):
        raise AssertionError(("incorrect patch length", len(target), center(n)))
    return inverse(416*n+135, target, backend)


def install(jobs, state=0, test=BOTH, backend="auto"):
    if state not in range(4):
        raise ValueError("expected a two-bit register")
    data = lower(tuple(jobs), tuple(test), backend)
    return Row(data+_word(PACKETS[ENCODE[state]], 8), 0, left=LEFT)


def _aperture(age, low):
    return _word(_evolve(HEADER, 2*age), 37)[low:36]


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    writers: str
    accepted: str
    states: tuple[int, ...]
    flips: tuple[tuple[int, int], ...]
    terminal: int
    ticks: int
    first_word: int | None
    first_break: int | None
    witness: int


def replay(jobs, state=0, test=BOTH, backend="auto", veto=None, through=None):
    """Sample every contact and register, then every station tick through the given date."""
    n = len(jobs)
    if veto is not None and veto not in range(n):
        raise ValueError("expected one valid zero-based child index")
    row = install(jobs, state, test, backend)
    windows, expected, flips = [], [], ()
    states, writers, accepted = [state], "", ""
    for k, job in enumerate(jobs):
        b, t, j = job.datum, 416*k, center(n)-192*k
        a = job.before[state]
        windows += [(t, j, 8), (t+130, j-60, 8), (t+136, j-222, 14), (t+137, j-207, 1)]
        expected += [_word(PACKETS[ENCODE[state]], 8), _word(PACKETS[ENCODE[a]], 8),
                     _aperture(2*b, 22), "1"]
        if not b:
            windows += [(t+142, j-216, 14), (t+143, j-201, 1)]
            expected += [_aperture(3, 22), "1"]
        else:
            windows.append((t+234, j-130, 20))
            expected.append(_aperture(51, 16))
        windows += [(t+234, j-127, 19), (t+234, j-108, 8), (t+234, j-119, 1)]
        expected += [_word(KEY[b], 19), _word(PACKETS[HELD[a]], 8), str(1-b)]
        if b:
            windows.append((t+235, j-109, 1))
            expected.append("1")
        if k == veto:
            flips = ((t+234, j-119),)
        c = b ^ (k == veto)
        r = RESULT[c][a]
        windows.append((t+286, j-132, 8))
        expected.append(_word(PACKETS[r], 8))
        writers += str(b)
        accepted += str(c)
        state = job.after[r]
        states.append(state)
    j, t = center(n)-192*n, 416*n
    out = test[state]
    windows += [(t, j, 8), (t+135, j-61, 1)]
    expected += [_word(PACKETS[ENCODE[state]], 8), str(out)]
    h = j-61-8696
    windows += [(t+8777, h, 4340), (t+8777, h+730, 12), (t+8778, h+743, 1)]
    expected += [profile(out), band(5+2*out, 6), "1"]
    if out:
        windows.append((t+8875, h+821, 19))
        expected.append(band(56, 9))
    else:
        windows.append((t+8783, h+736, 12))
        expected.append(band(8, 6))
    windows.append((finish(n), h+1-18, 18+(16 if out else 4)))
    expected.append(_word(24507, 18)+(_word(0xba07, 16) if out else "0100"))
    machine, actual = sample(row, windows, backend, flips=flips)
    for w, want, obs in zip(windows, expected, actual, strict=True):
        if want != obs:
            raise AssertionError(("physical mismatch", w, want[:60], obs[:60]))
    end = date(n) if through is None else through
    if end < 0:
        raise ValueError("expected nonnegative trace length")
    clock = tuple("".join(str(stock(j-95+t*10)) for j in range(5)) for t in range(101))
    first, word, hit = None, None, False
    old = [None]*101
    for u, w in enumerate(_trace(row, end, machine, flips)):
        i = u % 101
        if u >= 101 and first is None and old[i] != w[0]:
            first = u
        old[i] = w[0]
        if w == PATTERN and word is None:
            word = u
        if (u < finish(n) or not out) and w != clock[i]:
            raise AssertionError(("unexpected deviation before arrival", u))
        if u == date(n):
            hit = w == PATTERN
    if word != (date(n)-40 if out and end >= date(n)-40 else None):
        raise AssertionError(("unexpected first word", word))
    if first != (date(n)-18 if out and end >= date(n)-18 else None):
        raise AssertionError(("unexpected clock break", first))
    if out and end >= date(n) and not hit:
        raise AssertionError("missing western marker")
    return Result(machine, len(row.data), writers, accepted, tuple(states), flips,
                  out, end+1, word, first, date(n))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="11")
    parser.add_argument("--wait", type=int, default=0)
    parser.add_argument("--state", type=int, default=0)
    parser.add_argument("--veto", type=int)
    parser.add_argument("--through", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(wait_for(args.word, args.wait), args.state, BOTH, args.backend, args.veto, args.through))
