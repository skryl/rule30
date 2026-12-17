"""Padded sparse detector, moving archive and independent passive frame reader."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.balance import hidden_tile_balance as balance
from research.hidden_tile.overview.hidden_tile import _BACK
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary
from research.general.sparse_tag.sparse_tag import PROGRAM, deadline, packets, source


def log2(n):
    return max(0, n.bit_length() - 1)


def band(n):
    return 8 * 256 ** (log2(n // 8) // 8)


def capacity(n, count):
    """Count is the number of packets, independent of how many are high."""
    need = max((count + 3) // 4, (n + 1 + 3 * deadline(n)) // 256 + 1)
    return max(band(256 * (need - 1)), count)


def age(n, d):
    """Checkpoint age from the initial length and number of completed passes."""
    if not isinstance(d, int) or d < 0:
        raise ValueError("expected a nonnegative depth")
    # The uncompressed width is 7**d times the initial padded width.
    first = max(1, n)
    return d + 256 * (band(log2(first * 7**d)) - band(log2(first)))


def edge(w):
    return 20000 * capacity(len(w), len(packets(w))) + 2*len(w) + 2


def archive(w):
    """High to low, marker one, then (one,bit) pairs and a zero terminator."""
    message = "1" + "".join("1"+b for b in binary(w)) + "0"
    a = int(message, 2)
    for _ in range(edge(w)):
        a ^= (a >> 1) | (a >> 2)
    return format(a, "b")


def packed(w):
    p = packets(w)
    k = capacity(len(w), len(p))
    gap = k - len(p)
    return p + p + "0"*gap + "1"*gap


def encode(w):
    row = balance.install(packed(w))
    fence = 20000 * capacity(len(w), len(packets(w)))
    return Row(cone(row, row.start, fence+1) + archive(w)[::-1], row.start, "10", "0")

def inverse(word, steps):
    """Invert only the observed leading rays. Higher rays are blank."""
    cells = bytearray(int(word[::-1], 2).to_bytes((len(word)+7)//8, "little"))
    for _ in range(steps):
        outside = 0
        for j, byte in enumerate(cells):
            cells[j], outside = _BACK[outside][byte]
    return "".join(f"{b:08b}"[::-1] for b in cells)[:len(word)]


def message(visible):
    """Invert progressively more of the right edge until the first terminator."""
    right = visible.rfind("1")
    if right < 0:
        raise ValueError("missing edge")
    width = 8
    while True:
        first = max(0, right+1-width)
        message = inverse(visible[first:right+1][::-1], right)
        if message[0] != "1":
            raise ValueError("bad marker")
        for j in range(1, len(message), 2):
            if message[j] == "0":
                w = message[2:j:2]
                return w, right
        if first == 0:
            raise ValueError("missing terminator")
        width *= 2


def recover(visible):
    """Return a tape and elapsed physical time after certifying the right edge."""
    w, right = message(visible)
    return w, right - edge(w)


@dataclass(frozen=True)
class Frame:
    word: str
    depth: int
    elapsed: int
    phase: int
    width: int
    entries: tuple

    @property
    def tape(self):
        return "".join(b for _, b in self.entries)

    def render(self, limit=120):
        n = min(limit, self.width)
        fields = ["."]*n
        for i, b in self.entries:
            if i >= n:
                break
            fields[i] = b
        return "".join(fields) + ("…" if n < self.width else "")


def stage(w, d):
    """This is external work, performed only by the optional reader."""
    phase = 0
    entries = tuple(enumerate(binary(w)))
    for _ in range(d):
        out = []
        for i, b in entries:
            if b == "1":
                out.extend((7*i+j, x) for j, x in enumerate(PROGRAM.rules[phase]))
            phase = (phase + 1) % 14
        entries = tuple(out)
    return Frame(w, d, age(len(w), d), phase, max(1, len(w))*7**d, entries)


def observe(visible, radius):
    """Cells 0..radius on a live row. Trailing zeros may be run-length encoded.

    A return of None means the window has not certified the right end.
    Only the nonnegative half of the symmetric Lean window is used.
    """
    if not isinstance(radius, int) or radius < 0:
        raise ValueError("invalid radius")
    binary(visible)
    visible = visible[:radius+1]
    q = radius // 30000 - 1
    if q < 0 or "1" in visible[q:q+128]:
        return None
    w, t = recover(visible)
    d = 0
    while d <= t:
        at = age(len(w), d)
        if at == t:
            return stage(w, d)
        if at > t:
            break
        d += 1
    raise ValueError("outside the checkpoint schedule")


def replay(w, depth=0, backend="auto", *, alarm=True):
    """Replay a live frame and, optionally, every tick at the detector.

    The tag execution checks the reconstruction after the orbit was sampled.
    It never determines whether the detector fires.
    """
    p = packed(w)
    if not isinstance(depth, int) or depth < 0:
        raise ValueError("expected a nonnegative depth")
    row = encode(w)
    t = age(len(w), depth)
    horizon = balance.cutoff(len(p)) + 68 if alarm else 0
    width = row.start + len(row.data) + t + 160
    windows = [(j, -12, 13) for j in range(horizon+1)] if alarm else []
    insert = min(len(windows), t)
    windows.insert(insert, (t, 0, width))
    engine, raw = sample(row, windows, backend)
    active = raw[insert]
    # Sites beyond width are zero by the initial blank tail and the light cone.
    r = 30000 * (width + 2)
    found = observe(active, r)
    if found != stage(w, depth):
        raise AssertionError(("reader", w, depth, found))
    trace = source(w)
    if trace.mark is not None and depth >= len(trace.rounds):
        raise ValueError("checkpoint comes after the first marked pass")
    if depth < len(trace.rounds) and (found.phase, found.tape) != trace.rounds[depth][1:]:
        raise AssertionError((found, trace))
    first = None
    if alarm:
        records = raw[:insert] + raw[insert+1:]
        first = next((i for i, bits in enumerate(records) if bits == balance.MARKER), None)
        expected = None if trace.mark is None else 1224 + 7140*len(p) + 1326*p.count("1")
        if first != expected:
            raise AssertionError(("alarm", w, first, expected))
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
        print("first stationary 0010101101010", first)


if __name__ == "__main__":
    main()
