"""Reduced-window test fixtures for the raw square readers.

For exact first-row matches the header at T-1 is known on the queried
suffix. Invert three ordinary rows from the east for the opening, skip a
proven blank interval, and evolve eight literal western edge cells for the
closing. The preceding coast is omitted. Packet state is retained across
windows. This module is independent of address and receiver execution.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.track_flag.slate.track_flag_slate import (
    DuoReader, Reader, enabled, log2, query, ray_at, span, ticket,
)
from research.track_pair_read.overview.track_pair_read_serial import panel


def block(rows):
    """A concrete block start in the proof's power-of-two construction."""
    n = len(rows)
    if n <= 0 or n & (n-1):
        raise ValueError("side must be a power of two")
    if any(len(word) > n for word in rows):
        raise ValueError("row exceeds width")
    square = sum(body(word) << (3*n*i) for i, word in enumerate(rows))
    return (1 << (16*n*n)) + (square << (4+2*log2(n)))


def square(program, word, n):
    """Pack the first n rows, repeating the empty tape after a halt."""
    rows = [w for _, w in program.states(word, n-1)]
    return block(rows + [""]*(n-len(rows)))


def _opening(header, r):
    """Three successive predecessor rows for rays r-1, r and r+1."""
    carries = [0]*3

    def step(bit):
        column = [bit]
        for i, old in enumerate(carries):
            bit ^= bool(old)
            carries[i] = (old << 1 | bit) & 3
            column.append(bit)
        return column

    for bit in reversed(header):
        step(int(bit))
    left = -r-2
    seen = {}
    while left:
        key = tuple(carries)
        if key in seen:
            left %= seen[key]-left
            break
        seen[key] = left
        step(0)
        left -= 1
    for _ in range(left):
        step(0)
    return {i: step(0) for i in (r+1, r, r-1)}


def _edge(x):
    return (x << 2 ^ (x << 1 | x)) & 255


def _west(header, age):
    """Exact first eight western cells from the positive-time Rule 30 orbit."""
    x = int(header[:8][::-1], 2)
    seen = {}
    while age:
        if x in seen:
            age %= seen[x]-age
            break
        seen[x] = age
        x = _edge(x)
        age -= 1
    for _ in range(age):
        x = _edge(x)
    return x


def window(board, e, solo=True):
    """Return T-4..T-1, a blank count and F through the data sample."""
    b = log2(board.P)
    if not enabled(b, e):
        raise ValueError("disabled epoch")
    m = span(e, solo)
    r = ray_at(b, e, -4, solo)
    old = _opening(board.header, r)
    size = 1 if solo else 2
    head = tuple(sum(old[ray_at(b, e, j, solo)+i][-1-j] << i for i in range(size))
                 for j in range(-4, 0))
    x = _west(board.header, m+1)
    tail = []
    for j in range(m, m+(7 if solo else 3)):
        i = ray_at(b, e, j, solo)+2*(j+1)
        if not -1 <= i <= 8-size:
            raise AssertionError("outside computed front")
        tail.append((x << 1) >> (i+1) & ((1 << size)-1))
        x = _edge(x)
    return head, m, tuple(tail)


@dataclass(frozen=True)
class Replay:
    data: tuple
    reports: tuple


def replay(program, word, start, solo=True):
    """Replay every matching epoch of a block through local physical windows.

    Each front starts cold. The Lean every-tick result covers the omitted
    coasts. A block with a different first row is outside this fixture.
    """
    board = panel(program)
    n, _, slot = ticket(start)
    if slot or query(start) != body(word):
        raise ValueError("expected a matched block start")
    cls = Reader if solo else DuoReader
    buffer = cls(program).buffer
    data = []
    reports = []
    for e in range(start, start+16*n*n):
        head, count, tail = window(board, e, solo)
        reader = cls(program)
        reader.buffer = buffer
        for item in head:
            if reader.read(item):
                raise AssertionError("early report")
        # At most 36 zero ticks before the marker control is fixed or
        # cycles with period two. A fresh Duo trial stabilizes sooner.
        for _ in range(count if count <= 36 else 36+count % 2):
            if reader.read(0):
                raise AssertionError("report during the blank band")
        for j, item in enumerate(tail):
            before = buffer.index
            if reader.read(item):
                reports.append((e, count+j))
            if buffer.index != before:
                if j != len(tail)-1:
                    raise AssertionError("premature packet transfer")
                data.append(item & 1)
    return Replay(tuple(data), tuple(reports))
