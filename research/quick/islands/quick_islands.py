"""Run the fixed parity-and-test controller and the four-rule tag encoding."""
from research import REPO_ROOT
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick.lifetime.quick_lifetime_boxes import box, pack
from research.quick.mixer.quick_mixer import PAIRS, period_bits
from research.quick.sample.quick_sample import KEYS
from research.general.rule30.rule30 import Row, binary, words

# A pulse consists of its length and the two inverse boundary columns.
REST = (15, 0x5ff5, 2)
SWITCH = (45, 0x17fd6fd827f5, 0x80279002)
BRIDGE = (66, 0x2ffadff5bfeb7fee5, 0x10002000400002)
EMIT = (54, *PAIRS["emit"])
IDLE = (0, 0)
RULES = ("00", "1000", "", "")
BASE = "".join(map(str, period_bits(11775, 4096, 15, 11, 16+2145)))
TAIL = BASE[16:]


def loader(tape):
    """Route each input bit once. No source transition or parity scan."""
    w = tuple(map(int, binary(tape)))
    n = len(w)
    direct, writes, record = [IDLE]*n, [IDLE]*n, [IDLE]*n
    for i, b in enumerate(w):
        if i % 4 == 2:
            direct[i] = (b, b)
        elif i % 4 == 3:
            record[i] = (b, 0)
        elif i % 4 == 1 and n % 2 == 0:
            writes[i] = (b, b)
        else:
            writes[i] = (b, 0)
    return [(1, 0), *direct, (int(n % 4 != 2), 0), *writes, *record, (1, 0)]


def pulse(a, b):
    lead = (SWITCH, REST) if a else (REST,)*4
    test = (EMIT, BRIDGE) if b else (REST,)*8
    return (*lead, *test, *(REST,)*4)


def slot(i):
    """The slot used by the optional separated layout."""
    if i < 0:
        raise ValueError("negative instruction")
    s = 0
    for _ in range(i):
        s = 25 if not s else 20*s+97
    return s


def spread(ops):
    """Expand to isolated patches. Use short prefixes for physical replay."""
    out = []
    for i, op in enumerate(ops):
        out.extend([IDLE]*(slot(i)-len(out)))
        out.append(op)
    return out


def encode(ops, *, check=False):
    """Initial row only. Commands are consumed through ordinary evolution."""
    c = q = t = 0
    for a, b in ops:
        for n, v, u in pulse(a, b):
            c |= v << t
            q |= u << t
            t += n
    assert t == 240*len(ops)
    width = 16+4290*len(ops)
    extent = width+(2145 if check else 0)
    terminal = BASE[:16]+TAIL*((extent-16+2144)//2145)
    if t:
        high = 1 << (t-1)
        rail = bytearray(extent)
        for i, z in enumerate(terminal):
            rail[i] = 48+(c & 1)
            c, q = ((c >> 1) | (high if z == "1" else 0)) ^ (c | q), c
        west = rail.decode("ascii")
    else:
        west = terminal
    if check:
        assert west[width:] == TAIL
    return Row(west[:width][::-1]+f"{0x2a8:010b}"[::-1], 1-width, TAIL)


def board(tape):
    return encode(loader(tape))


def source(tape):
    """FIFO reference through all original symbols and their first writes.

    The proof shows no later generation can add a mark. Dates are
    assigned only here, for comparison with observed detector events.
    """
    queue = deque(binary(tape))
    n = len(queue)
    writers = []
    hits = []
    j = 0
    while queue and j < n+len(writers):
        x = queue.popleft()
        if x == "1":
            if j % 4 == 2:
                i = j+1 if j < n else n+2+writers[j-n]
                hits.append((j, 240*i+77))
            app = RULES[j % 4]
            queue.extend(app)
            if j < n:
                writers.extend([j]*len(app))
        j += 1
    return tuple(hits)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    through: int
    reports: tuple[int, ...]
    edited: tuple[int, ...] | None
    registers: str
    marks: tuple[int, ...]


def signals(ops, through, flip=None):
    q = 0
    reports = []
    registers = []
    for j in range(through//240):
        a, b = ops[j] if j < len(ops) else IDLE
        if flip == 240*j:
            q ^= 1
        registers.append(str(q))
        q ^= a
        if flip == 240*j+60:
            q ^= 1
        if b and not q:
            reports.append(240*j+77)
        q ^= b
    return tuple(reports), "".join(registers)


def replay(tape, *, backend="auto", flip=None, written=False, extra=1):
    ops = loader(tape)
    if extra < 0:
        raise ValueError("negative extra interval")
    if flip is not None and not 0 <= flip < len(ops):
        raise ValueError("edit outside the finite program")
    if written and (flip is None or ops[flip][1]):
        raise ValueError("choose the slot of a silent write")
    x = encode(ops, check=True)
    through = 240*(len(ops)+extra)
    windows = [(t, 0, 10) for t in range(through+1)]

    def observe(change=None):
        mode, rows = sample(x, windows, backend, flip=None if change is None else (change, 7))
        if change is not None:
            z = rows[change]
            rows[change] = z[:7]+str(1-int(z[7]))+z[8:]
        raw = tuple(t for t, z in enumerate(rows) if z[1:6] == "00001")
        registers = "".join(z[7] for z in rows[:-1:240])
        assert (raw, registers) == signals(ops, through, change)
        for j, (a, _) in enumerate(ops):
            assert int(rows[240*j+11][0]) == 1-a
            if change != 240*j:
                assert rows[240*j][7] == rows[240*j][9]
            after = int(registers[j]) ^ a ^ (change == 240*j+60)
            assert int(rows[240*j+60][7]) == after
        return mode, raw, registers

    mode, raw, registers = observe()
    hits = source(tape)
    assert raw == tuple(t for _, t in hits)
    changed = None if flip is None else observe(240*flip+60*written)[1]
    return Result(mode, len(x.data), through, raw, changed, registers, tuple(j for j, _ in hits))


def validate():
    """Regenerate all prefix and routing data and compare to the Lean files."""
    directory = REPO_ROOT / "Rule30"
    for name, (n, c, q), swap in (("Rest", REST, True), ("Switch", SWITCH, False),
                                  ("Bridge", BRIDGE, False)):
        for edit in (False, True):
            if edit and name == "Bridge":
                continue
            module = name+("Edit" if edit else "")
            lean = (directory/f"QuickIslands{module}.lean").read_text()
            for v, tag in enumerate(("false", "true")):
                initial = sorted(KEYS[v])
                data = [x ^ (64 if edit else 0) for x in initial]
                assert data == sorted(data)
                for t in range(n):
                    if edit or t:
                        assert f"| {tag}, {t} => {box(data)}" in lean
                    left = (c >> t) & 1
                    assert all(x % 32 != 16 and (left or (x & 1) == ((q >> t) & 1))
                               for x in data)
                    next_words = [((2*x+left) ^ (x | (x >> 1))) & 65535
                                  for z in data for x in (z, z+65536)]
                    data = sorted(set(next_words))
                    positions = {x: i for i, x in enumerate(data)}
                    edges = pack(7, (positions[x] for x in next_words))
                    assert len(data) <= 128
                    assert f"| {tag}, {t} => {edges}" in lean
                assert set(data) == KEYS[v ^ swap ^ edit]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="11001100")
    parser.add_argument("--flip", type=int, metavar="SLOT")
    parser.add_argument("--written", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--all", type=int, metavar="N")
    args = parser.parse_args()
    if args.check:
        validate()
    if args.all is None:
        print(replay(args.tape, flip=args.flip, written=args.written, backend=args.backend))
    else:
        print(sum(1 for w in words(args.all) if replay(w, backend=args.backend)), "checked")
