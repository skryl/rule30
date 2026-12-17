"""A period-eleven clock with a latched break."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from pathlib import Path

from research.compass_queue.flare_grove.compass_queue_flare_grove import TABLE, plan, source
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

SEED = 0x1AAA5A8E
WIDTHS = (35, 7)


def pack(width, values):
    total = 0
    for i, x in enumerate(values):
        assert 0 <= x < 1 << width
        total |= x << (width*i)
    return total


def drive(pulse):
    return (0x7CB, 0) if pulse else (0x7C3, 0x38)


def tick(z, c):
    return (2*z+c) ^ (z | z >> 1)


def successors(src, w, c, d):
    for x in sorted(src):
        for z in (x, x+(1 << w)):
            yield tick(z, c) % (1 << d)


@lru_cache(None)
def cover(latched):
    """Close under both choices of a fresh bit at every tick."""
    w = WIDTHS[latched]
    start = {2 if latched else SEED}
    while True:
        levels = [(w, start)]
        for t in range(11):
            nxt = successors(levels[-1][1], w, drive(False)[0] >> t & 1, w)
            levels.append((w, set(nxt)))
        if levels[-1][1] <= start:
            return levels[:-1]
        start = start | levels[-1][1]


@lru_cache(None)
def levels(latched, pulse):
    if not pulse:
        return cover(latched) + [cover(latched)[0]]
    states = [cover(latched)[0]]
    d = 7 if latched else 10
    for t in range(10):
        w, xs = states[-1]
        nxt = successors(xs, w, drive(True)[0] >> t & 1, d)
        states.append((d, set(nxt)))
    return states + [cover(True)[0]]


def edges(latched, pulse):
    layers = levels(latched, pulse)
    a, q = drive(pulse)
    ans = []
    for t, ((w, src), (d, dst)) in enumerate(zip(layers, layers[1:])):
        c = a >> t & 1
        assert c or all(x & 1 == q >> t & 1 for x in src)
        route = {x: i for i, x in enumerate(sorted(dst))}
        ans.append(pack(7, (route[y] for y in successors(src, w, c, d))))
    return ans


def traces(latched, pulse):
    words = []
    for i in range(3):
        word = 0
        for t, (_, states) in enumerate(levels(latched, pulse)[:-1]):
            bits = {x >> i & 1 for x in states}
            if len(bits) == 1:
                word |= bits.pop() << t
            else:
                assert latched and i == 2 and t in (1, 3, 8, 10)
        words.append(word)
    return words


def choices():
    """Check all sixteen possible eleven-tick traces under neutral input."""
    words = [0x20 + sum((j >> i & 1) << t for i, t in enumerate((1, 3, 8, 10)))
             for j in range(16)]
    current = {x: 65535 for x in range(512)}
    blocks = []
    for t in range(35):
        phase = t % 11
        c = 0x7AF >> phase & 1
        yes = sum(1 << j for j, q in enumerate(words) if q >> phase & 1)
        nxt = {}
        edges = []
        for x in sorted(current):
            mask = current[x] & (yes if x & 1 else 65535 ^ yes)
            for y in successors((x,), 9, c, 9):
                if mask:
                    nxt[y] = nxt.get(y, 0) | mask
                    edges.append(y)
                else:
                    edges.append(None)
        route = {x: i for i, x in enumerate(sorted(nxt))}
        entries = pack(25, (x + 512*current[x] for x in sorted(current)))
        links = pack(9, (route[y] if y is not None else 0 for y in edges))
        blocks.append((entries, links, len(current)))
        current = nxt
    assert not current
    return blocks


POSITIONS = (0, 1, 5, 6, 7, 8, 10)
FULL = (1 << 128)-1


@lru_cache(None)
def keep(t, v):
    if t not in POSITIONS:
        return FULL
    i = POSITIONS.index(t)
    return sum(1 << j for j in range(128) if j >> i & 1 == v)


def fifth(first, second):
    """Exclude equal consecutive eleven-tick blocks at site five."""
    root = {x >> 2: FULL for x in range(2048) if x & 127 in cover(True)[0][1]}
    assert len(root) == 192
    lookup = {x: i for i, x in enumerate(sorted(root))}
    address = pack(8, (lookup.get(x, 0) for x in range(512)))
    rows = []
    current = root
    for t in range(22):
        p = first if t < 11 else second
        c = (0x7CF if p else 0x7AF) >> (t % 11) & 1
        nxt, links = {}, []
        for x, m in sorted(current.items()):
            mask = m & keep(t % 11, x >> 2 & 1)
            for y in successors((x,), 9, c, 9):
                if mask:
                    nxt[y] = nxt.get(y, 0) | mask
                links.append(y if mask else None)
        slots = {x: i for i, x in enumerate(sorted(nxt))}
        classes = {m: i for i, m in enumerate(sorted(set(current.values())))}
        assert len(classes) < 64 and len(slots) < 256
        entries = []
        for i, (x, m) in enumerate(sorted(current.items())):
            entries.append(x + 512*classes[m] + (slots.get(links[2*i], 0) << 15)
                           + (slots.get(links[2*i+1], 0) << 23))
        rows.append((len(entries), pack(31, entries), pack(128, classes)))
        current = nxt
    assert not current
    return address, rows


def validate():
    """Rebuild the finite certificates and compare the exact Lean constants."""
    root = REPO_ROOT / "Rule30"
    table = (root / "QuickStopTable.lean").read_text().splitlines()
    for m in (False, True):
        for b in (False, True):
            lead = f"  | {str(m).lower()}, {str(b).lower()}, "
            for j, (w, states) in enumerate(levels(m, b)[:-1]):
                val = hex(pack(35, sorted(states)))
                key = f"{lead}{j}" if j else f"  | {str(m).lower()}"
                assert f"{key} => ⟨{w},{len(states)},{val}⟩" in table
            for j, val in enumerate(edges(m, b)):
                assert f"{lead}{j} => {hex(val)}" in table
            for j, val in enumerate(traces(m, b)):
                assert f"{lead}{j} => {hex(val)}" in table
    table = (root / "QuickStopSieve.lean").read_text().splitlines()
    for t, (x, y, n) in enumerate(choices()):
        assert f"  | {t} => ⟨{n},{hex(x)},{hex(y)}⟩" in table
    table = (root / "QuickStopFifthTable.lean").read_text().splitlines()
    for u, v in ((False, False), (False, True), (True, False)):
        address, blocks = fifth(u, v)
        assert f"def root : Nat := {hex(address)}" in table
        for t, (n, x, y) in enumerate(blocks):
            assert any(f"  | {a}, {b}, {t} => ⟨{n},{hex(x)},{hex(y)}⟩" in table
                       for a in ("_", str(u).lower()) for b in ("_", str(v).lower()))


def field():
    c, q = drive(False)
    values = []
    for _ in range(5+2*143):
        values.append(str(c & 1))
        c, q = ((c >> 1) | ((c & 1) << 10)) ^ (c | q), c
    assert values[5:5+143] == values[5+143:]
    return "".join(values[:5]), "".join(values[5:5+143])


PRELUDE, TAIL = field()
RHYTHM = "01100100111"
EARLY = "10101111100"


def encode(bits, depth=0):
    """Install all candidate slots in one patch. Each operand sets one drive."""
    n = len(binary(bits))
    if depth < 0:
        raise ValueError("negative depth")
    c = q = 0
    for k, b in enumerate(bits):
        for j, v in enumerate((False, b == "1")):
            a, g = drive(v)
            c |= a << (22*k+11*j)
            q |= g << (22*k+11*j)
    width = 5+286*n
    terminal = PRELUDE + TAIL*(2*n+1)
    high = 1 << (22*n-1) if n else 0
    west = bytearray(len(terminal))
    for i, bit in enumerate(terminal):
        west[i] = 48 + (c & 1) if n else ord(bit)
        c, q = ((c >> 1) | (high if bit == "1" else 0)) ^ (c | q), c
    assert west[width:].decode() == TAIL
    east = f"{SEED:035b}"[::-1] + "0"*(3*(1 << depth)-1) + "1"
    return Row(west[:width].decode()[::-1]+east, 1-width, TAIL)


def install(flags):
    n = len(binary(flags))
    return encode("0"*plan(n)+flags, n.bit_length()-1)


def trial_bits(flags, extra):
    """Sample a literal FIFO on every phase-five command after every mark."""
    if extra < 0:
        raise ValueError("negative extra trial count")
    first = plan(len(flags))
    v = source(flags)
    slots = first+len(flags)+extra
    writes = ""
    bits = []
    for j, (p, w) in enumerate(TABLE.states(v, 6*slots-1)):
        assert w
        if p == 5:
            bits.append(w[0])
            if j//6 >= first:
                assert j >= len(v) and writes[j-len(v)] == w[0]
        if w[0] == "1":
            writes += TABLE.rules[p]
    assert "".join(bits) == "0"*first+flags+"0"*extra
    return "".join(bits)


@dataclass(frozen=True)
class Result:
    flags: str
    backend: str
    patch: int
    trials: int
    through: int
    marks: tuple[int, ...]
    alarms: tuple[int, ...]
    first_miss: int | None
    edits: int


def raw(row, count, backend="auto", edit=None):
    windows = [(t, 0, 6) for t in range(22*count)]
    return sample(row, windows, backend, flip=None if edit is None else (edit, 4))


def verify(bits, rows):
    """Use only the recorded spacetime bits for each physical observation."""
    alarms = tuple(t for t, row in enumerate(rows) if row[:4] == "0001")
    marks = []
    expected = []
    memory = 0
    for k, bit in enumerate(bits):
        b = int(bit)
        t = 22*k
        assert rows[t+14][0] == bit
        assert int(rows[t+17][3]) == int(memory == b)
        assert int(rows[t+19][1]) == 1-memory
        if b:
            marks.append(6*k+5)
            expected.append(t+15+memory)
            memory = 1
    assert tuple(expected) == alarms
    beat = "".join(row[5] for row in rows)
    early = "".join(row[3] for row in rows)
    miss = expected[0]+4 if expected else None
    for s, word, needle, ahead in ((beat, RHYTHM, "000", 0), (early, EARLY, "0110", 2)):
        change = next((t for t in range(11, len(s)) if s[t] != s[t-11]), None)
        start = s.find(needle)
        assert change == (miss-ahead if miss is not None else None)
        assert change == (start+len(needle)-1 if start >= 0 else None)
        assert s[:change] == (word*(len(bits)*2))[:change]
        if change is not None:
            assert s[change-11] == "1" and s[change] == "0"
    on = False
    for k in range(1, len(rows)//11):
        on |= k % 2 == 1 and bits[k//2] == "1"
        u = 11*k
        assert (beat[u-11:u] != beat[u:u+11]) == on
    return tuple(marks), alarms, miss


def replay(flags, *, extra=8, backend="auto", edits=False):
    bits = trial_bits(flags, extra)
    x = install(flags)
    engine, rows = raw(x, len(bits), backend)
    marks, alarms, first = verify(bits, rows)
    if edits:
        for i, b in enumerate(flags):
            other = flags[:i]+str(1-int(b))+flags[i+1:]
            t = 22*(plan(len(flags))+i)+18
            _, goal = raw(install(other), len(bits), backend)
            _, changed = raw(x, len(bits), backend, edit=t)
            assert [j for j in range(6) if rows[t][j] != goal[t][j]] == [4]
            assert all(u[5] == v[5] for u, v in zip(changed, goal, strict=True))
            assert changed[t+1:] == goal[t+1:]
            verify(trial_bits(other, extra), goal)
    return Result(flags, engine, len(x.data), len(bits), len(rows)-1, marks,
                  alarms, first, len(flags) if edits else 0)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("flags", nargs="?", default="0010")
    parser.add_argument("--all", type=int, metavar="MAX_FLAGS")
    parser.add_argument("--extra", type=int, default=8)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edits", action="store_true")
    args = parser.parse_args()
    validate()
    if args.all is None:
        print(replay(args.flags, extra=args.extra, backend=args.backend, edits=args.edits))
        return
    m = 1
    count = edits = 0
    while m <= args.all:
        for bits in product("01", repeat=m):
            result = replay("".join(bits), extra=args.extra, backend=args.backend,
                            edits=args.edits)
            count += 1
            edits += result.edits
        m *= 2
    print(f"{count} inputs checked, {edits} one-cell exchanges")


if __name__ == "__main__":
    main()
