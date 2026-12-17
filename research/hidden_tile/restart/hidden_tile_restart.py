"""Autonomous chains of Rule 30 count comparisons with a stationary nine-site alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from subprocess import run

from research.hidden_tile.overview.hidden_tile import WORDS, _BACK
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, HEADER, PIN
from research.hidden_tile.difference.hidden_tile_difference import END, MARKER, stop
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PULSE = "".join(str(x & 3) for x in CLOCK)
GUARDS = {2: "0000000010000100", 4: "001011111001011011"}


def gap(size):
    """Wait while the western stripe grows right, then complete the handoff."""
    return 10 + 9 * (size // 2 + 10)


def _stripe(a, b):
    return ("10" * ((b - a) // 2 + 1))[a % 2:a % 2 + b - a]


def _inverse_python(target, ticks, clock):
    n = len(target) + 3 * ticks
    # The target starts at an even site. The adjacent exterior bit is zero.
    data = _stripe(-3 * ticks, 0)
    full = (data + target)[::-1]
    cells = [int(full[i:i + 8][::-1], 2) for i in range(0, n, 8)]
    for i in reversed(range(ticks)):
        pair = int(clock[i % len(clock)])
        for j, c in enumerate(cells):
            cells[j], pair = _BACK[pair][c]
    return "".join(f"{c:08b}" for c in reversed(cells))[-n:]


def _inverse(target, ticks, clock):
    """Invert the row below a certified upper pair stream, before launch only."""
    if not PIN.is_file():
        return _inverse_python(target, ticks, clock)
    text = f"{ticks} {clock} {target}\n"
    value = run([PIN, "--load"], input=text, text=True, capture_output=True,
                check=True).stdout.strip()
    if len(binary(value)) != len(target) + 3 * ticks:
        raise RuntimeError("invalid restart word")
    return value


@dataclass(frozen=True)
class Stage:
    word: str
    threshold: int
    guard: str

    @property
    def stop(self):
        return stop(len(self.word), self.threshold)

    @property
    def top(self):
        return 324 + 1140 * len(self.word) + len(self.guard)


def _stage(index, word, threshold):
    binary(word)
    stop(len(word), threshold)
    if index == 0:
        return Stage(word, threshold, "")
    if len(word) > 4:
        raise ValueError("the verified continuations take up to four data bits")
    n = 2 if len(word) <= 2 else 4
    return Stage("0" + word.ljust(n, "0"), threshold, GUARDS[n])


@dataclass(frozen=True)
class Loaded:
    stage: Stage
    row: Row
    delay: int


def _plant(a, next_row):
    m = next_row.start + len(next_row.data) + 11
    delay = gap(m)
    edge = m - 11 - delay
    known = "12" if edge % 2 == 0 else "21"
    pause = _inverse(next_row.data, delay, known)
    contact = pause + _stripe(edge, -21) + "0000010"
    low = _inverse(contact, a.stop, PULSE)
    data = "".join(BLOCKS[int(b)] for b in reversed(a.word))
    patch = low + END + WORDS[0] * (51 * a.threshold) + data + HEADER + a.guard
    start = next_row.start - 4 * (delay + a.stop)
    if start + len(patch) != a.top:
        raise AssertionError("misaligned comparison row")
    return Loaded(a, Row(patch, start, "01", WORDS[0]), delay)


def _prepare(records):
    stages = [_stage(i, w, k) for i, (w, k) in enumerate(records)]
    if not stages:
        raise ValueError("expected a first comparison")
    next_row = Row(_stripe(-22, -3), -22, "01", WORDS[0])
    result = []
    for a in reversed(stages):
        loaded = _plant(a, next_row)
        result.append(loaded)
        next_row = loaded.row
    return result[::-1]


def install(records):
    """Each record is (binary word, threshold). The first length is unrestricted."""
    return _prepare(records)[0].row


@dataclass(frozen=True)
class Result:
    patch_size: int
    horizon: int
    restarts: tuple[int, ...]
    first: int | None


def replay(records, *, extra=68, backend="auto"):
    """Check every detector tick and each full row exposed by a tied pulse."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    jobs = _prepare(records)
    row = jobs[0].row
    start = 0
    first = None
    handoffs = []
    for i, loaded in enumerate(jobs):
        a = loaded.stage
        # Counts predict observations only after the complete row is installed.
        h = a.word.count("1")
        if h != a.threshold:
            first = start + (1224 + 7140 * len(a.word) + 1326 * h
                             if h < a.threshold else a.stop + 16)
            break
        start += a.stop + loaded.delay
        if i + 1 < len(jobs):
            handoffs.append((start, jobs[i + 1].row))
    horizon = sum(a.stage.stop + a.delay for a in jobs) + extra
    windows = [(t, -11, 9) for t in range(horizon + 1)]
    for t, nxt in reversed(handoffs):
        windows.insert(t, (t, nxt.start, len(nxt.data)))
    name, data = sample(row, windows, backend)
    for t, nxt in handoffs:
        if data.pop(t) != nxt.data:
            raise AssertionError(("rearmed row mismatch", t))
    hit = next((i for i, word in enumerate(data) if word == MARKER), None)
    if first != hit:
        raise AssertionError((first, hit))
    if hit is None and any(w[:8] != "01010101" for w in data[start:]):
        raise AssertionError("lost the terminal pin")
    return name, Result(len(row.data), horizon, tuple(t for t, _ in handoffs), hit)


def _record(text):
    word, k = text.rsplit("=", 1)
    return word, int(k)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("records", type=_record, nargs="+", metavar="WORD=COUNT")
    parser.add_argument("--extra", type=int, default=68)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.records, extra=args.extra, backend=args.backend))
