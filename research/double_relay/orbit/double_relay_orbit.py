"""Restored X zero tests, leading-edge control and a growing phase register."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.restore.double_relay_restore import BORROW, _check, location, words
from research.double_relay.signed.double_relay_signed import _compile, _step, _width
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


class Start(NamedTuple):
    k: int
    base: int
    lag: int
    row: Row
    raw: int


class Visit(NamedTuple):
    digit: int
    launch: int
    tick: int
    site: int
    control: int
    opening: int
    output: int
    change_b: int
    bit: int


class Result(NamedTuple):
    period: int
    distances: tuple
    signed: tuple
    visits: tuple


def _advance(x, t):
    for _ in range(t):
        x ^= x >> 1 | x >> 2
    return x


def _undo(row):
    """Invert one moving tick, including the eventually periodic western tail."""
    if row.right != "0":
        raise ValueError("need a blank right tail")
    near = far = 0
    patch = []
    for bit in reversed(row.data):
        near, far = int(bit) ^ (near | far), near
        patch.append(str(near))
    seen, tail = {}, []
    while True:
        i = len(tail) % len(row.left)
        key = near, far, i
        if key in seen:
            cut = seen[key]
            data = patch+tail[:cut]
            return Row("".join(reversed(data)), row.start-cut, "".join(tail[cut:]))
        seen[key] = len(tail)
        near, far = int(row.left[i]) ^ (near | far), near
        tail.append(str(near))


def launch(a, *, k=None, edit=None, backend="auto"):
    """Compile X once. A diagnostic edit occurs only after the orbit starts."""
    k = _width(a, k, 0)
    _check(a, k, edit)
    lag, base = 11*k+3, 18*k+6
    data = _compile(words(a, k)+((3, 5, 23),), "1", backend)
    if len(data) != base:
        raise AssertionError("wrong launch offset")
    raw = int(data[::-1], 2)+(BORROW << base)
    ordinary = _advance(raw, lag)
    row = Row(f"{ordinary:0{base+10}b}"[::-1], -base)
    for _ in range(lag):
        row = _undo(row)
    if int(cone(row, -base, 10)[::-1], 2) != raw:
        raise AssertionError("bad inverse")
    if edit is not None:
        t, site = location(0, *edit)
        raw = _advance(_advance(raw, t) ^ (1 << (site-t+base)), lag-t)
    else:
        raw = ordinary
    if raw & 31 not in (19, 27):
        raise AssertionError("missing leading word")
    return Start(k, base, lag, row, raw)


@lru_cache(maxsize=32)
def period(raw):
    """Find the exact period of the moving nonnegative rays."""
    x, n = _step(raw), 1
    while x != raw:
        x = _advance(x, n)
        n *= 2
    return n


def install(a, b=0, *, k=None, backend="auto"):
    """Materialize a phase-b seed. Positive phase patches grow with the wait."""
    if not isinstance(b, int) or b < 0:
        raise ValueError("expected a natural phase")
    st = launch(a, k=k, backend=backend)
    if not b:
        return st.row
    p = period(st.raw)
    while p <= st.lag:
        p *= 2
    wait = p*b-st.lag
    raw = _advance(st.raw << (2*wait), wait)
    return Row(f"{raw:b}"[::-1], -2*wait-st.base)


def _schedule(raw, p, width, phases):
    halo = max(16, 2*width+4)
    while True:
        states = [raw << halo]
        for _ in range(phases):
            states.append(_advance(states[-1], p))
        distances = []
        for i in range(width):
            delta = states[1 << i] ^ states[0]
            if delta.bit_length() > halo:
                raise AssertionError("failed upper return")
            if not delta:
                break
            distances.append(halo+1-delta.bit_length())
        if len(distances) == width and distances[-1] < halo:
            return states, halo, tuple(distances)
        halo *= 2


def _read(states, halo, distances, n):
    value = 0
    for i, dist in enumerate(distances):
        if (states[n] ^ states[value]) >> (halo-dist) & 1:
            value += 1 << i
    return value


def _gate(x, j, side):
    q = x >> (j+3+side) & 1
    pattern = 19+8*q if side else 9+4*q
    if x >> (j+1) & ((1 << (4+side))-1) != pattern:
        raise AssertionError("bad signal")
    a = x >> j & 1
    y = _advance(x, 3-side)
    out = y >> j & 1
    change_b = (x ^ y) >> (j-1) & 1
    if out != a ^ q or change_b != (a if side else out):
        raise AssertionError("incorrect local write")
    return y, q, a, out, change_b


def replay(a, b=0, *, k=None, width=3, count=4, edit=None, backend="auto"):
    """Check the contacts, later reads, inter-digit transfers and signed writes."""
    if not isinstance(b, int) or b < 0 or count < 1 or width < 1:
        raise ValueError("need a natural phase and positive count and width")
    if b+count > 1 << width:
        raise ValueError("increase width to read an exact signed value")
    st = launch(a, k=k, edit=edit, backend=backend)
    raw = st.raw
    p = period(raw)
    while p <= st.lag:
        p *= 2
    width += 1  # include the sign bit
    end = max(2 << (width-1), b+count-1+(1 << (width-1)))
    states, halo, distances = _schedule(raw, p, width, end)
    for n in range(end+1):
        if _read(states, halo, distances, n) != n % (1 << width):
            raise AssertionError("bad phase")
    visits = {}
    zero = raw >> 3 & 1
    for i, d in enumerate(distances):
        j = halo-d
        arrival, side = divmod(d, 2)
        delay = 3-side
        step = 1 << i
        bias = (1-side) ^ (arrival & 1)
        history = []
        changed = None
        for n in range(0, end+1, step):
            x = _advance(states[n], arrival)
            y, q, a0, out, delta = _gate(x, j, side)
            if q != zero ^ (arrival & 1):
                raise AssertionError("misrouted zero control")
            other = _gate(x ^ (1 << (j+3+side)), j, side)
            if out ^ other[3] != 1 or delta ^ other[4] != 1-side:
                raise AssertionError("bad control intervention")
            if changed is not None:
                z = _advance(changed, p*step-delay)
                changed, choice, initial, value, change = _gate(z, j, side)
                if (choice, initial, value, change) != (q, 1-a0, 1-out, 1-delta):
                    raise AssertionError("lost earlier output edit")
            else:
                changed = y ^ (1 << j)
            history.append(y)
            t = st.lag+n*p+arrival
            visits[n, i] = Visit(i, n, t, t-st.base-d, q, a0, out, delta, out ^ bias)
        if i+1 < width:
            target = halo-distances[i+1]
            mask = ((1 << (j-target))-1) << (target+1)
            for here, there in zip(history, history[1:]):
                patch = here ^ ((here ^ there) & mask)
                if ((patch ^ here) >> j) != 1:
                    raise AssertionError("wrong block")
                if not ((_advance(patch, p*step) ^ there) >> target & 1):
                    raise AssertionError("lost inter-digit transfer")
    values = []
    for n in range(b, b+count):
        value = 0
        for i in range(width):
            last = (n >> i) << i
            bit = visits[last, i].bit
            if bit == visits[last+(1 << i), i].bit:
                raise AssertionError("inconsistent next-visit readout")
            value += bit << i
        if value >> (width-1):
            value -= 1 << width
        if value != (-1-n if zero else n):
            raise AssertionError("incorrect signed readout")
        values.append(value)
    return Result(p, distances, tuple(values), tuple(visits.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int, nargs="?", default=0)
    parser.add_argument("--k", type=int)
    parser.add_argument("--width", type=int, default=3)
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--edit", type=int, nargs=2, metavar=("DIGIT", "PHASE"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
        print("Period", result.period, "tap distances", result.distances)
        print("Signed writes", result.signed, "verified contacts", len(result.visits))
        for visit in result.visits:
            if visit.launch == 0:
                print(visit)
    except ValueError as exc:
        parser.error(str(exc))
