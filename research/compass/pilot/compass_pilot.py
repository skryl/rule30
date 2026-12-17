"""Calibrated moving one-cell pilot recognizer on Ring and Queue.

The schedule generator depends on the board alone. Its clock, tap addresses,
mask bits and separators are external. The decision logic uses finite memory.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import binary


def update(state, bit):
    """Accumulate the nine hypothetical completion flags."""
    phase, offset, bad = state
    if bit:
        for length in range(3):
            for total in range(3):
                if 2 in (phase, (phase+length+offset) % 3,
                         (phase+2*length+2*offset+total) % 3):
                    bad |= 1 << (3*length+total)
    if bad == 511:
        return 0, 0, bad
    return (phase+1) % 3, (offset+2*bit) % 3, bad


def compile_dfa():
    """Breadth-first state numbering, same order as CompassPilotTable."""
    states = [(0, 0, 0)]
    labels = {states[0]: 0}
    rows, flags = [], []
    for state in states:
        phase, offset, bad = state
        flags.append(bool(bad & (1 << (3*phase+offset))))
        row = []
        for bit in (0, 1):
            dest = update(state, bit)
            if dest not in labels:
                labels[dest] = len(states)
                states.append(dest)
            row.append(labels[dest])
        rows.append(tuple(row))
    return tuple(states), tuple(rows), tuple(flags)


STATES, TRANSITION, FLAG = compile_dfa()
PANEL = Board(0, queue.header(ring.PILOT))


def classify(word):
    key = 0
    for bit in binary(word):
        key = TRANSITION[key][int(bit)]
    return FLAG[key]


def solve(bits):
    """Mask for a power-of-two half-period H, given A(0) through A(H).

    D[i] is the i-th binary difference at zero. Solve in the basis
    (1+z)^i first and then expand to ordinary sample indices.
    """
    h = len(bits)-1
    if h <= 0 or h & (h-1) or bits[0] == bits[-1]:
        raise ValueError("expected a complementary endpoint at a power of two")
    x = int(binary(bits)[::-1], 2)
    d = 0
    for i in range(h+1):
        d |= (x & 1) << i
        x ^= x >> 1
    coeff = 1
    for i in range(1, h+1):
        coeff |= ((coeff & (d >> (h-i))).bit_count() & 1) << i
    mask = 0
    basis = 1
    for i in range(h+1):
        if coeff >> i & 1:
            mask ^= basis
        basis ^= basis << 1
    return f"{mask:0{h+1}b}"[::-1]


def columns(board):
    """Exact cyclic time columns of the reference seed moving one ray left.

    At ray j keep a[j] and a[j] OR a[j+1], little-endian in time.
    The latter controls toggles of the next ray. A period doubles iff
    an odd number of toggles occurs. Check each full cyclic recurrence.
    """
    if board == "ring":
        seed = "1"
        period, current, toggle = 2, 1, 3  # alternating exterior at ray zero
    elif board == "queue":
        seed = PANEL.header
        period, current, toggle = 1, 1, 1
    else:
        raise ValueError("expected ring or queue")
    ray = len(seed)-1
    while True:
        ray -= 1
        if toggle.bit_count() & 1:
            toggle |= toggle << period
            current |= current << period
            period *= 2
        mask = (1 << period)-1
        lower = (toggle << 1) & mask
        shift = 1
        while shift < period:
            lower ^= (lower << shift) & mask
            shift *= 2
        if ray >= 0 and seed[ray] == "1":
            lower ^= mask
        after = (lower >> 1) | ((lower & 1) << (period-1))
        if lower ^ after != toggle:
            raise AssertionError(("column recurrence", ray))
        current, toggle = lower, lower | current
        yield ray, period, current


@dataclass(frozen=True)
class Epoch:
    k: int
    ray: int
    step: int
    mask: str
    reference: str

    @property
    def start(self):
        return (6*self.step) << self.k

    @property
    def end(self):
        return ((7*self.step) << self.k)+1

    def samples(self):
        for i, bit in enumerate(self.mask):
            yield self.start+i*self.step, self.ray, int(bit)


def schedule(board):
    """An infinite input-independent script, including unused bit addresses."""
    p = ring.P if board == "ring" else PANEL.P
    k = 0
    for ray, period, value in columns(board):
        h = 1 << k
        if ray >= -2 or not (value >> ((p*h) % period) & 1):
            continue
        data = value.to_bytes((period+7)//8, "little")
        trace = []
        for i in range(2*h):
            t = (p*i+1) % period
            trace.append(str((data[t//8] >> (t % 8)) & 1))
        if any(trace[i] == trace[h+i] for i in range(h)):
            raise AssertionError(("complement", k))
        reference = "".join(trace)
        yield Epoch(k, ray, p, solve(reference[:h+1]), reference)
        k += 1


@dataclass(frozen=True)
class Report:
    tick: int
    marked: bool
    letters: str
    reads: int


def scan(board, read):
    """The reader receives only (tick, moving ray), plus the fixed script.

    'letters' and 'reads' are diagnostic outputs. Neither drives a transition.
    """
    reads = key = 0
    letters = []
    if board == "ring":
        a, b = read(0, 15), read(1, 14)
        reads = 2
        pending = 0 if a else 1 if b else None
        if pending is None:
            return Report(1, FLAG[key], "", reads)
        width = 4
    else:
        width, pending = 3, None
    for epoch in schedule(board):
        if epoch.k % width not in (1, 2):
            continue
        parity = 0
        for tick, ray, mask in epoch.samples():
            parity ^= mask & read(tick, ray)
            reads += 1
        if epoch.k % width == 1:
            saved = parity
            continue
        if pending is not None:
            letters.append(str(pending))
            key = TRANSITION[key][pending]
        if board == "ring":
            pending = 0 if saved == pending else None if parity == pending else 1
        else:
            pending = saved if parity else None
        if pending is None:
            return Report(epoch.end, FLAG[key], "".join(letters), reads)


def replay_ring(word, backend="auto", width=128):
    """Verify every observed cell and the installed strip with native cones.

    The omitted rays below -width cannot affect any retained ray.
    """
    stamp = ring.P*ring.launch(0, word)+1
    row = ring.clipped(ring.BASE, stamp, width)
    ring.verify(ring.BASE, {(stamp, -width, width+150): row.data}, width, backend)
    reader = ring.Observer(row, None, width)
    report = scan("ring", lambda t, j: int(reader.window(t, j)))
    name = ring.verify(row, reader.samples, width, backend)
    return name, report


def projection(board, index):
    """Exact orbit emulator by time columns, with the installation phase loaded.

    This mode does not materialize the whole patch or run the native checker.
    The scanner never sees index or an unshifted reference trace from here.
    """
    p = ring.P if board == "ring" else PANEL.P
    stamp = p*index+1
    series = columns(board)
    ray, period, value = next(series)
    data = value.to_bytes((period+7)//8, "little")
    if board == "ring":
        row = ring.clipped(ring.BASE, stamp % 26, 0)
        head = ring.Observer(row, None, 0)

    def cell(tick, j):
        nonlocal ray, period, value, data
        if board == "ring" and j >= 0:
            return int(head.window(tick, j))
        if j > ray:
            raise ValueError("expected descending moving rays")
        while j < ray:
            ray, period, value = next(series)
            data = None
        if data is None:
            data = value.to_bytes((period+7)//8, "little")
        t = (tick+stamp) % period
        return (data[t//8] >> (t % 8)) & 1

    return cell


def replay(board, word, backend="auto"):
    if board == "ring" and backend != "columns":
        return replay_ring(word, backend)
    if board == "queue" and backend not in ("auto", "columns"):
        raise ValueError("Queue uses the cyclic-column emulator")
    source = ring if board == "ring" else queue
    return "columns", scan(board, projection(board, source.launch(0, word)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", choices=("ring", "queue"))
    parser.add_argument("words", nargs="+")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in args.words:
        name, report = replay(args.board, word, args.backend)
        if report.letters != word or report.marked != classify(word):
            raise AssertionError((word, report))
        print(args.board, name, report)
