"""Two productive appendant selections on one Rule 30 characteristic.

One strip is installed at X. Raw samples from X, Y, Z and the
site-8 clock are the only inputs to the finite receiver.
"""

import argparse
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import block
from research.compass_growth.counter_race_pair_tag_shift_column.compass_growth_counter_race_pair_tag_shift_column import EMPTY
from research.compass_growth.counter_race_pair_tag_shift_column_nine.compass_growth_counter_race_pair_tag_shift_column_nine import direct
from research.compass_growth.counter_race_pair_tag_shift_payload.compass_growth_counter_race_pair_tag_shift_payload import A, C, base, propagates
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary, compile_trace


P = "001000"
V = "100010"
PROGRAM = Program((A, A, V, V, A+P, P+P, "", A, A, A, "", ""))
FREE = tuple(i for i in range(19) if i not in (8, 10))


def smallest(length):
    """Least eligible n. The sampled calibration must still succeed."""
    if length < 1:
        raise ValueError("expected a nonempty payload")
    n = (3*length+2)//13
    return n+(n+length) % 2


@dataclass(frozen=True)
class Layout:
    n: int
    payload: str

    def __post_init__(self):
        if (self.n < 0 or not binary(self.payload) or self.c < len(self.payload)+1
                or block(self.n) != 2*self.c+len(self.payload)-1):
            raise ValueError("expected block(n)=2c+length-1 with c > length > 0")

    @property
    def c(self):
        return (block(self.n)+1-len(self.payload))//2

    @property
    def delay(self):
        return 22*self.c

    @property
    def stop(self):
        return 22*(3*self.c+len(self.payload)-1)

    @property
    def ports(self):
        x = 44*block(self.n)+256+22*(len(self.payload)-1)+3
        return 8, x, x+self.delay, x+2*self.delay

    def word(self, marked):
        original = "".join(C[x]+A for x in self.payload)
        return original+(A+P)*(self.c-len(self.payload)-1)+A+A+("0" if marked else "")

    def times(self, j):
        """End of each 13-sample report window."""
        return 22*j+12, self.delay+22*j+12, 2*self.delay+22*j+1


# One bit in each integer represents one candidate assignment.
# The low and high halves differ only in the next payload bit.
_HALF = 1 << 13
_WIDTH = 2*_HALF
_ALL = (1 << _WIDTH)-1


@lru_cache(maxsize=14)
def stripe(k):
    return (_ALL // ((1 << (1 << k))+1)) << (1 << k)


def reverse(stream):
    """The triangular inversion in compile_trace, simultaneous on all candidates."""
    east = [0]*len(stream)
    right = []
    for x in stream:
        right.append(east[0])
        east = [a ^ (b | c) for a, b, c in zip([x]+east, east, east[1:]+[0])]
    cells = []
    while stream:
        cells.append(stream[0])
        right, stream = stream, [t ^ (a | b) for t, a, b in zip(stream[1:], stream, right)]
    return cells


def edge(cells):
    return [a ^ (b | c) for a, b, c in zip(cells, [0]+cells, [0, 0]+cells)]


def eligible(cells, delay, stream, start, mask):
    for _ in range(delay):
        cells = edge(cells)
    q = cells
    for t, bit in enumerate(stream):
        if t >= start and (t % 11 in (0, 2) or t % 22 == 1):
            mask &= ~(bit ^ q[t])
            if not mask:
                break
        q = edge(q)
    return cells, mask


@lru_cache(maxsize=512)
def fill(prefix, delay, last):
    """Pick ignored samples before seeing the upcoming bit.

    Try all 17 free positions in batches. Both extensions and
    both delays must work with one choice of filler.
    """
    for offset in range(0, 1 << len(FREE), _HALF):
        gap = [0]*19
        for k, i in enumerate(FREE):
            gap[i] = stripe(k) if k < 13 else _ALL*((offset >> k) & 1)
        stream = [int(x)*_ALL for x in prefix]+gap+[_ALL, stripe(13), int(last)*_ALL]
        cells = reverse(stream)
        mask = _ALL
        for _ in range(2):
            cells, mask = eligible(cells, delay, stream, len(prefix), mask)
            if not mask:
                break
        mask &= mask >> _HALF
        if mask:
            j = (mask & -mask).bit_length()-1
            return "".join(str((x >> j) & 1) for x in gap)
    raise ValueError("the chosen prefix and delay have no common local fill")


def strip(layout):
    text = ""
    for j, x in enumerate(layout.payload):
        last = j+1 == len(layout.payload)
        if j:
            text += fill(text, layout.delay, last)
        text += "1"+x+str(int(last))
    if not all(propagates(text, k*layout.delay) for k in (1, 2)):
        raise AssertionError("serial verification of the two returns failed")
    return text


def encode(layout, marked):
    z = base(layout.n, layout.c+len(layout.payload)-1, marked)
    cells = compile_trace(strip(layout)).data
    return Row(z.data+cells, z.start, z.left)


def rotate(word, shifted):
    return "0"+word[:5] if shifted else word


def interpret(token, words, flags):
    """Single pulse lookup using the three data registers and six state bits."""
    odd, old_x, old_y, cx, cy, cz = flags
    a, b, c = words
    x = not cx and a[0] == "1"
    y = not cy and b[0] == "1"
    shut = cx or a[2] == "1", cy or b[2] == "1", cz or c[2] == "1"
    preview_y = not shut[1] and b[11] == "1"
    preview_z = not shut[2] and c[11] == "1"
    padding = odd and (old_y or (not cy and not old_x and not preview_y))
    shifted = token.head == "0"
    if preview_z:
        out = rotate(V if c[12] == "1" else A, shifted)
    elif y:
        out = rotate(P if b[1] == "1" else A, shifted)
    elif x:
        out = C[a[1]]
    else:
        out = rotate(P if padding else A, shifted)
    return out, (not odd, x, y, *shut)


def observe(streams):
    """Only the four raw columns enter the observer.

    A tuple of six bits is reported as one string on each first
    pulse. Empty string is the terminal report. Idle ticks give None.
    """
    buffers = ("",)*4
    flags = (False,)*6
    for sample_bits in zip(*streams, strict=True):
        buffers = tuple((w+x)[-13:] for w, x in zip(buffers, sample_bits, strict=True))
        if len(buffers[0]) < 13:
            yield None
            continue
        token = direct(buffers[0][:9])
        if token == EMPTY:
            yield ""
            return
        if token.gate != 1:
            yield None
            continue
        word, flags = interpret(token, buffers[1:], flags)
        yield word


def measure(layout, marked, through, backend, flip=None):
    ports = layout.ports
    windows = ((t, p, 1) for t in range(through+1) for p in ports)
    _, samples = sample(encode(layout, marked), windows, backend, flip=flip)
    if flip and flip[1] in ports:
        i = 4*flip[0]+ports.index(flip[1])
        samples[i] = str(1-int(samples[i]))
    return tuple("".join(samples[i::4]) for i in range(4))


class Trial(NamedTuple):
    streams: tuple
    reports: tuple
    items: tuple
    alarms: tuple


def verify(layout, marked, reports):
    queue = deque((x, (-1, i)) for i, x in enumerate(layout.word(marked)))
    items = []
    for t, word in enumerate(reports):
        if t < 12 or (t-12) % 11:
            if word is not None:
                raise AssertionError(("off clock", t, word))
            continue
        if not queue:
            if marked or word != "":
                raise AssertionError(("empty", t, word))
            break
        if not word or len(word) != 6:
            raise AssertionError(("missing group", t))
        for value in word:
            x, origin = queue.popleft()
            if x != value:
                raise AssertionError(("head", t, x, value, origin))
            i = len(items)
            items.append((x, origin))
            app = PROGRAM.rules[i % 12] if x == "1" else ""
            queue.extend((b, (i, k)) for k, b in enumerate(app))
    for j, x in enumerate(layout.payload):
        p = 4+12*j+int(x)
        q = 12*(layout.c+j)+2*int(x)+int(marked)
        r = 6*(4*layout.c-1+2*j)+4+int(marked)
        if items[q] != ("1", (p, 2*int(x))) or items[r] != (x, (q, 4)):
            raise AssertionError(("chain", p, q, r, items[q], items[r]))
    return tuple(items)


def replay(n, payload, marked=False, *, laps=12, backend="auto"):
    layout = Layout(n, payload)
    if laps < 0:
        raise ValueError("negative continuation length")
    streams = measure(layout, marked, layout.stop+12+11*laps, backend)
    reports = tuple(observe(streams))
    alarms = tuple(streams[0].find(p)+len(p)-1 if p in streams[0] else None
                   for p in ("10100101", "1111"))
    if alarms != ((None, None) if marked else (layout.stop+8, layout.stop+11)):
        raise AssertionError(("alarm", alarms))
    return Trial(streams, reports, verify(layout, marked, reports), alarms)


class Change(NamedTuple):
    edit: tuple
    sample_times: tuple
    word_times: tuple
    before: tuple
    after: tuple


def interrupt(n, payload, j, d, marked=False, *, backend="auto"):
    """Compare the three corresponding words for one intervention."""
    layout = Layout(n, payload)
    if not 0 <= j < len(payload) or not 0 <= d <= 2*layout.delay:
        raise ValueError("expected a valid bit index and a point along the two legs")
    sample_times = tuple(22*j+1+layout.delay*k for k in range(3))
    flip = sample_times[0]+d, layout.ports[1]+d
    times = layout.times(j)
    words = []
    for edit in (None, flip):
        streams = measure(layout, marked, times[-1], backend, edit)
        reports = tuple(observe(streams))
        got = tuple(reports[t] for t in times)
        expected = tuple(int(payload[j]) ^ int(edit is not None and d <= k*layout.delay)
                         for k in range(3))
        if expected != tuple(int(streams[k+1][s]) for k, s in enumerate(sample_times)):
            raise AssertionError("unexpected raw triple")
        check = (C[str(expected[0])], rotate(P if expected[1] else A, marked),
                 rotate(V if expected[2] else A, marked))
        if got != check:
            raise AssertionError(("wrong words", got, check))
        words.append(got)
    return Change(flip, sample_times, times, *words)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("payload")
    cli.add_argument("--n", type=int)
    cli.add_argument("--marked", action="store_true")
    cli.add_argument("--interrupt", type=int)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    n = smallest(len(args.payload)) if args.n is None else args.n
    geometry = Layout(n, args.payload)
    trial = replay(n, args.payload, args.marked, backend=args.backend)
    print("stations", geometry.ports, "delay", geometry.delay)
    print("commands", len(trial.items), "alarms", trial.alarms)
    if args.interrupt is not None:
        for d in (0, geometry.delay//2, 3*geometry.delay//2):
            print(interrupt(n, args.payload, args.interrupt, d, args.marked, backend=args.backend))
