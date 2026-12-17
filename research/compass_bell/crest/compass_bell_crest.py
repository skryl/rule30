"""A chronological Bell receiver on the two compact Crest examples.

The only information the reader gets at installation is the current
moving row. A tap selects the input. Every decision afterwards is a
comparison on real cells. The addresses and the saved vector are
external. A matched pair of sites is stationary during one read.

The default calculation evolves 64 moving rays and an intact 143-cell
right period. --verify also installs the full finite patch and compares
all 64 observed rays on every row with the native light-cone runner.
"""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run
from tempfile import TemporaryFile

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell.port.compass_bell_port import Board, build, extend, header, install
from research.general.orbits.orbits import EXE, cone
from research.general.rule30.rule30 import Program, binary

TRI = Target(Program(("1", "", "10")), 1)
LOW, HIGH = -52, 12
WIDTH = HIGH-LOW
MASK = (1 << WIDTH)-1
TAIL = 143
WRAP = WIDTH+TAIL
STRIP = (1 << WRAP)-1
STOP = {True: 1_690_650, False: 852_000}


def shade(p, j, bit):
    return (0 if p.armed(j) else 2) if bit == "1" else 1


def body(p, j, word):
    """The quotient less one. Only initial input and appendants are coded."""
    value, suffix = 0, None
    for i in reversed(range(len(binary(word)))):
        color = shade(p, j+i, word[i])
        rate = (51 if suffix is None else 13+2*suffix)+2*color
        value = 64*value+63-rate
        suffix = color
    return value


def turns(p, n, v):
    if not v:
        return 0
    q, rem = divmod(64*body(p, n, v)+38-2*shade(p, n, v[0]), 13)
    if rem:
        raise AssertionError("nonintegral number of returns")
    return q


def size(a):
    return 32 << (6*a)


def date(p, j, word):
    return size(1+j)*(1+body(p, j, word))


def bits(row):
    return int(cone(row, LOW, HIGH+TAIL)[::-1], 2)


def columns(x, count):
    """No imposed input. The right exterior copies its own 143-cell period."""
    for _ in range(count):
        yield x & MASK
        x = step(x)


def step(x):
    x |= ((x >> WIDTH) & 3) << WRAP
    return (x ^ (x >> 1 | x >> 2)) & STRIP


@dataclass(frozen=True)
class Layout:
    board: Board
    masks: dict
    opening: dict
    clears: dict
    panel: int
    pattern: int
    gaps: dict


@lru_cache(maxsize=1)
def layout():
    """Calibrate profiles by solving the columns independently of the replay."""
    board = build("", 17)
    if board.low != LOW or board.seed.start != -14:
        raise AssertionError("unexpected tap or edge")
    a, b, phases = header()
    clocks = {t: h << (-12-LOW) for h, t in phases.items()}
    head = {word: date(TRI, 0, word) for word in ("1", "10")}
    samples = {t: clocks[t % 416] for t in head.values()}
    for rank in (2, 3):
        for i in range(13):
            t = size(rank)*i
            samples[t] = clocks[t % 416]
    period, mask = 416, 8191 << (-12-LOW)
    masks, gaps = {}, {}
    for j in range(-13, LOW-1, -1):
        a, b, flip = extend(a, b, period)
        if flip:
            period *= 2
            mask |= 1 << (j-LOW)
            for t in samples:
                samples[t] |= (a >> (t % period) & 1) << (j-LOW)
            tap = board.taps.index(j)+1
            if tap % 6 == 0:
                masks[tap//6] = mask
                gaps[tap//6] = board.seed.start-j
        elif board.seed[j]:
            a ^= (1 << period)-1
    panel = ((1 << (1-board.seed.start))-1) << (board.seed.start-LOW)
    opening = {w: samples[t] & masks[len(w)] for w, t in head.items()}
    clears = {k: {samples[size(k)*i] & masks[k] for i in range(13)} for k in (2, 3)}
    return Layout(board, masks, opening, clears, panel, bits(board.seed) & panel, gaps)


class Reader:
    """One comparison at each row, then optionally spend or load returns."""

    def __init__(self, first, cfg):
        self.cfg = cfg
        self.word = "1" if first >> (cfg.board.taps[5]-LOW) & 1 else "10"
        self.slot, self.rear = 0, len(self.word)
        self.mask = cfg.masks[self.rear]
        self.hits = {cfg.opening[self.word]}
        self.more = self.echo = 0
        self.opens, self.matches = [], []

    def inspect(self, t, row):
        if row & self.mask not in self.hits:
            return
        self.matches.append(t)
        if self.more:
            self.more -= 1
            return
        if self.echo:
            self.mask = self.cfg.masks[self.old_rear]
            self.hits = {row & self.mask}
            self.more, self.echo = self.echo-1, 0
            return
        j, n = self.slot, self.rear
        bit = row >> (11-LOW) & 1
        self.opens.append((t, j, n, bit))
        self.slot = j+1
        self.old_rear = n
        v = TRI.program.rules[j % TRI.size] if bit and n > j else ""
        self.rear = max(j+1, n+len(v))
        if n == j+1:
            self.more = body(TRI, n, v)
        elif n > j+1:
            self.echo = turns(TRI, n, v)
        self.mask = self.cfg.masks[1+self.slot]
        self.hits = self.cfg.clears[1+self.slot]


def pair(rows, distance, anchor):
    """Compare the stationary pair with the independent westbound 01 test."""
    m = distance//2
    right = anchor-m
    silent = all((rows[i] >> (right-i-1) & 3) == 0 for i in range(m))
    heard = silent and all(rows[i] >> (right-i) & 1 for i in (m, (distance+1)//2))
    passed = all((rows[j//2] >> (anchor-j) & 1) == (1-j % 2)
                 for j in range(1, distance+1))
    clear = not (rows[0] >> (anchor-distance) & ((1 << distance)-1))
    if not (clear == heard == passed):
        raise AssertionError(("unlabelled pair", distance, clear, heard, passed))
    return heard


@dataclass(frozen=True)
class Report:
    backend: str
    patch: int
    ticks: int
    input: str
    openings: tuple
    matches: tuple
    panels: int
    first_shallow: int
    first_fixed: int
    alarms: tuple


def track(rows, stop, cfg):
    """Read through stop. The additional rows finish tests already in flight."""
    history = deque()
    waiting = deque()
    reports = []
    anchor = cfg.board.seed.start-LOW
    panels = 0
    initial = fixed = pending = None
    for now, row in enumerate(rows):
        if not now:
            r = Reader(row, cfg)
            rear = r.rear
            shallow = cfg.gaps[rear]
        if now <= stop:
            if pending and pending[0] == now:
                rear, pending = pending[1], None
            if row & cfg.panel == cfg.pattern:
                panels += 1
                waiting.append((now, cfg.gaps[rear]))
            old = r.rear
            r.inspect(now, row)
            if old != r.rear:
                if pending:
                    raise AssertionError("overlapping rear instructions")
                pending = (now+11-cfg.board.seed.start+1, r.rear)
        history.append(row)
        if len(history) > 20:
            history.popleft()
        if waiting and now == waiting[0][0]+19:
            t, d = waiting.popleft()
            if pair(history, d, anchor):
                reports.append((t, t+(d+1)//2, cfg.board.seed.start+t-d//2))
            if initial is None and pair(history, shallow, anchor):
                initial = t
            if fixed is None and pair(history, cfg.gaps[2], anchor):
                fixed = t
    if waiting:
        raise AssertionError("incomplete observations")
    return r, panels, initial, fixed, reports


def native(x, count, backend, trace):
    """Stream the native output to disk to avoid holding millions of strings."""
    with TemporaryFile(mode="w+") as request:
        request.write(cone(x, LOW, HIGH+2*(count-1))+"\n")
        request.writelines(f"{t} 0 {WIDTH}\n" for t in range(count))
        request.seek(0)
        run([EXE, backend], stdin=request, stdout=trace, check=True)
    trace.seek(0)
    return trace.readline().strip().decode()


def checked(rows, raw):
    for t, (bits_, line) in enumerate(zip(rows, raw, strict=True)):
        if len(line) != WIDTH+1 or int(line[-2::-1], 2) != bits_:
            raise AssertionError(("native mismatch", t))
        yield bits_


def replay(bit=True, *, verify=False, backend="auto", extended=False):
    """The horizon affects only the finite replay. It never enters a decision."""
    cfg = layout()
    word = "1" if bit else "10"
    start = 13*size(len(word))//2
    stop = STOP[bit]
    if extended and not bit:
        stop = 72_155_140
        if verify:
            raise ValueError("use --extended separately from the native replay")
    count = stop+20
    x = bits(cfg.board.seed)
    for _ in range(start):
        x = step(x)
    patch = 150+33*(96+start) % 143+2*start-cfg.board.seed.start
    rows = columns(x, count)
    if verify:
        if not EXE.is_file() or backend == "python":
            raise ValueError("make orbit_fast and select a native backend")
        installed = install(cfg.board, start, backend)
        if bits(installed) != x or len(installed.data) != patch:
            raise AssertionError("installation")
        with TemporaryFile() as raw:
            name = native(installed, count, backend, raw)
            result = track(checked(rows, raw), stop, cfg)
    else:
        name = "periodic strip"
        result = track(rows, stop, cfg)
    r, panels, initial, fixed, alarms = result
    # This independent source trace is used only after the reader has finished.
    expected = []
    for j, (_, tape) in enumerate(TRI.program.states(word, 3)):
        t = date(TRI, j, tape)-start
        if t > stop:
            break
        expected.append((t, j, j+len(tape), int(tape[0])))
    if r.opens != expected or r.word != word:
        raise AssertionError(("openings", expected, r.opens))
    want = [(1_690_624, 1_690_637, 1_690_597)] if bit else []
    if extended and not bit and len(r.matches) != 44:
        raise AssertionError("missing return to the saved snapshot")
    if alarms != want:
        raise AssertionError(("alarms", alarms))
    return Report(name, patch, count, word, tuple(r.opens), tuple(r.matches),
                  panels, initial, fixed, tuple(alarms))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--extended", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for branch in (True, False):
        print(replay(branch, verify=args.verify, backend=args.backend, extended=args.extended))
