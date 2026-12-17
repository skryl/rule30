"""Sparse tag alarm and frame reader sharing literal comparison packets."""

from argparse import ArgumentParser
from dataclasses import replace
from functools import lru_cache

from research.hidden_tile.curtain import hidden_tile_curtain as curtain
from research.general.sparse_tag_frames import sparse_tag_frames as frames
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.sparse_tag.sparse_tag import fields, source


def room(n):
    return max(2*n, 2*frames.band(256*max(0, (n+3)//4-1)))


def top(n):
    return curtain.size(room(n)) - 11


def edge(n):
    return top(n) + 2*n + 1


def address(n, i):
    return top(n) - 26 - 132*curtain.budget(room(n)) - 8280*(i+1) + 153


@lru_cache(maxsize=16)
def face(n):
    """Unary length at the right edge. Same bits on every input of this length."""
    a = int("1" + "10"*n + "0", 2)
    for _ in range(edge(n)):
        a ^= (a >> 1) | (a >> 2)
    return format(a, "b")[::-1]


def plan(w):
    """A first-pass operand carrying the input, followed by sign comparisons."""
    n = len(binary(w))
    first = w.translate(str.maketrans("01", "10"))
    second = "".join("0" if i % 14 == 3 else b for i, b in enumerate(w))
    word = (first + second).ljust(room(n), "0")
    later = fields(w)[len(w[3::14]):]
    return [(word, n), *curtain.signed(later)]


def encode(w):
    row = curtain.install(plan(w))
    if row.start + len(row.data) != top(len(w)):
        raise AssertionError("misaligned packet header")
    return Row(row.data + face(len(w)), row.start, row.left, "0")


def age(n, depth):
    return 12 * frames.age(n, depth)


def recover(visible, start):
    marker, right = frames.message(visible[-start:])
    n = len(marker)
    t = right - edge(n)
    if "1" in marker or t < 0:
        raise ValueError("invalid length marker")
    if not n:
        return "", t
    west = address(n, n-1) + t
    if west < start:
        return None
    # The rollback needs only the prefix through the last sampled packet.
    # East of the rightmost one, the moving input pair is always 00.
    prefix = visible[west-start:right-start+1][::-1]
    initial = frames.inverse(prefix, t)
    w = "".join("1" if initial[edge(n)-address(n, i)] == "0" else "0"
                for i in range(n))
    return w, t

def observe(visible, start, radius):
    """Read a window with zeros after its endpoint and unspecified cells to the west.

    The arguments give the visible cells, their absolute start and the radius.
    If the west portion is too short for all operands, ask for more.
    """
    if not isinstance(radius, int) or radius < 0 or not isinstance(start, int) or start > 0:
        raise ValueError("invalid window")
    if start < -radius:
        visible, start = visible[-radius-start:], -radius
    visible = binary(visible[:radius-start+1])
    q = radius//100000-1
    if q < 0 or "1" in visible[q-start:q-start+128]:
        return None
    decoded = recover(visible, start)
    if decoded is None:
        return None
    w, t = decoded
    depth = 0
    while age(len(w), depth) < t:
        depth += 1
    if age(len(w), depth) != t:
        raise ValueError("outside the checkpoint schedule")
    return replace(frames.stage(w, depth), elapsed=t)


def prediction(queries):
    """Reference first tick or finite cutoff, independent of physical simulation."""
    now, first = 0, None
    for i, (word, k) in enumerate(queries):
        count = word.count("1")
        if first is None and count < k:
            first = now + curtain.cutoff(len(word), count) + 1156
        size = curtain.size(len(queries[i+1][0])) if i+1 < len(queries) else 6
        now += curtain.cutoff(len(word), k) + curtain.gap(size)
    return first, now+68


def replay(w, depth=0, backend="auto", *, alarm=True):
    row = encode(w)
    t = age(len(w), depth)
    n = len(w)
    start = min(0, address(n, n-1)) if n else 0
    p = edge(n) + t
    expected, horizon = prediction(plan(w))
    checks = [(j, -170, 171) for j in range(horizon+1)] if alarm else []
    insert = min(len(checks), t)
    checks.insert(insert, (t, start, p-start+1))
    engine, raw = sample(row, checks, backend)
    found = observe(raw.pop(insert), start, 100000*(p+2))
    if found != replace(frames.stage(w, depth), elapsed=t):
        raise AssertionError(("bad frame", w, depth, found))
    trace = source(w)
    if trace.mark is not None and depth >= len(trace.rounds):
        raise ValueError("checkpoint comes after the first marked pass")
    if depth < len(trace.rounds) and (found.phase, found.tape) != trace.rounds[depth][1:]:
        raise AssertionError((found, trace))
    first = next((j for j, bits in enumerate(raw) if bits == curtain.MARKER), None)
    if alarm and (first != expected or (first is None) != (trace.mark is None)):
        raise AssertionError(("alarm", w, first, expected, trace))
    return engine, found, first


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", help="input bits, use '' for the empty word")
    cli.add_argument("--depth", type=int, default=0, help="completed passes before or at the first reporting pass")
    cli.add_argument("--reader-only", action="store_true", help="sample the checkpoint only")
    cli.add_argument("--backend", default="auto", choices=("auto", "scalar", "avx2", "avx512", "python"))
    a = cli.parse_args()
    engine, frame, first = replay(a.word, a.depth, a.backend, alarm=not a.reader_only)
    print(engine, "recovered", repr(frame.word), "depth", frame.depth, "at tick", frame.elapsed)
    print("external frame phase", frame.phase, "width", frame.width, frame.render())
    if not a.reader_only:
        print("first stationary 171-bit match", first)


if __name__ == "__main__":
    main()
