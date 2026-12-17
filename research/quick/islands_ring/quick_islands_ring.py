"""The periodic register readout and a six-phase cyclic tag comparison."""
from research import REPO_ROOT
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick.islands.quick_islands import BRIDGE, REST, pulse
from research.quick.mixer.quick_mixer import PAIRS
from research.general.rule30.rule30 import Row, binary, words

from research.quick.lifetime.quick_lifetime_boxes import box, pack
from research.quick.sample.quick_sample import KEYS

CLOCK = 0x15FE
NEIGHBOR = 0x1E001
BRIDGE_BITS = 0x748A00
GUARD = 0x61F8
WIDTHS = (((0, 16), (1, 15), (3, 14), (4, 13)),
          ((0, 16), (1, 14), (11, 13), (16, 12), (18, 11), (23, 10)))


def drive(t):
    if t < 23:
        return BRIDGE_BITS >> t & 1, GUARD >> t & 1
    p = (t-22) % 17
    return CLOCK >> p & 1, NEIGHBOR >> p & 1


def reduce_time(t):
    return t if t < 29 else 29+(t-29) % 17


def tables(v):
    """Close the protected width at each phase under both fresh bits."""
    states = [(16, KEYS[v])]
    edges = []
    for t in range(46):
        n, src = states[t]
        c, d = drive(t)
        assert c or all((x & 1) == d for x in src)
        assert len({x % 32 for x in src}) == 1
        assert all((x % 32 == 16) == bool(v and t >= 26 and (t-26) % 17 in (0, 7))
                   for x in src)
        m = next(m for start, m in reversed(WIDTHS[v]) if start <= t+1)
        neighbors = [((2*x+c) ^ (x | x >> 1)) % (1 << m)
                     for y in sorted(src) for x in (y, y+(1 << n))]
        if t < 45:
            states.append((m, set(neighbors)))
        u, target = states[reduce_time(t+1)]
        assert m == u and len(target) < 128
        order = {x: i for i, x in enumerate(sorted(target))}
        edges.append(pack(7, (order[x] for x in neighbors)))
    traces = [sum((next(iter(a)) >> i & 1) << t for t, (_, a) in enumerate(states))
              for i in range(5)]
    return states, edges, traces


def validate():
    """Check the two invariant tables and the spatial background."""
    path = REPO_ROOT / "Rule30" / "QuickIslandsRingTable.lean"
    lean = path.read_text().splitlines()
    for v, label in enumerate(("false", "true")):
        masks, edges, traces = tables(v)
        for t, (m, mask) in enumerate(masks):
            if t:
                assert f"  | {label}, {t} => ⟨{m},{box(mask)}⟩" in lean
            assert f"  | {label}, {t} => {edges[t]}" in lean
        for i, word in enumerate(traces):
            assert f"  | {label}, {i} => {hex(word)}" in lean
    a, b = tables(0)[0][38], tables(1)[0][39]
    route = pack(7, (sorted(b[1]).index((2*y ^ (y | y >> 1)) % (1 << b[0]))
                     for x in sorted(a[1]) for y in (x ^ 4,)))
    assert route in path.with_name("QuickIslandsRingGate.lean").read_text()
    assert FIELD[296:296+816] == FIELD[296+816:296+2*816]


def _field(n):
    a, b = CLOCK, NEIGHBOR
    for _ in range(n):
        yield a >> 1 & 1
        a, b = ((a >> 1) | ((a & 1) << 16)) ^ (a | b), a


FIELD = "".join(map(str, _field(296+2*816)))
TAIL = FIELD[296:296+816]
V = "001000"
RULES = (V+"000", "000"+V, V, V, V, V)


def _save(value):
    if value is None:
        return pulse(0, 0)
    lead = pulse(1, 0)[:2] if value else (REST,)*4
    return ((54, *PAIRS["clear"]), BRIDGE, *lead, *((REST,)*4))


def controls(tape):
    """Only length, position and one input bit at a time enter the driver."""
    n = len(binary(tape))
    result = [pulse(1, 0)]
    for i, a in enumerate(tape):
        b = int(a == "1" and i % 6 == 5)
        result.append(pulse(b, b))
    result.append(pulse(1, 0))
    result.extend(_save(True if b == "1" else None) for b in tape)
    result.append(_save(None if n % 6 == 3 else False))
    for i, a in enumerate(tape):
        b = int(a == "1" and n % 3 == 0)
        result.extend((pulse(b*(i % 6 == 1), 0), pulse(b, b), pulse(b*(i % 6 == 0), 0)))
    assert len(result) == 5*n+3
    assert all(sum(k for k, _, _ in op) == 240 for op in result)
    return result


def ready(n):
    return 240*(2*n+3)


def cutoff(n):
    return 240*(5*n+3)


def width(n):
    return 3608+34560*(5*n+3)


def encode(tape, *, cone=None):
    """Install the full patch, or just the necessary sites for a finite replay."""
    c = q = ticks = 0
    for op in [*controls(tape), ((23, BRIDGE_BITS, GUARD),)]:
        for k, a, b in op:
            c |= a << ticks
            q |= b << ticks
            ticks += k
    n = len(tape)
    assert ticks == cutoff(n)+23
    limit = width(n) if cone is None else min(width(n), cone+1)
    extent = limit+(816 if limit == width(n) else 0)
    terminal = FIELD[:296]+TAIL*((extent+815)//816)
    cells = bytearray(extent)
    high = 1 << (ticks-1)
    for i in range(extent):
        cells[i] = 48+(c & 1)
        c, q = ((c >> 1) | (high if terminal[i] == "1" else 0)) ^ (c | q), c
    if limit == width(n):
        assert cells[limit:].decode("ascii") == TAIL
    return Row(cells[:limit].decode("ascii")[::-1]+f"{0x2a8:010b}"[::-1], 1-limit, TAIL)


@dataclass(frozen=True)
class Result:
    backend: str
    through: int
    consumed: int
    reports: tuple[int, ...]
    marks: tuple[int, ...]
    suppressed: bool | None
    late: tuple[int, ...] | None


def delay(k):
    cycles, j = divmod(k, 12)
    return 24+17*cycles+j+j//6


def source(tape, rounds):
    """Run the literal FIFO. Record each first-generation symbol's writer."""
    n = len(binary(tape))
    queue = deque((b, None) for b in tape)
    hits = []
    for i in range(n):
        b, _ = queue.popleft()
        if b == "1":
            if i % 6 == 5:
                hits.append((i, 240*(i+1)+77))
            queue.extend((a, i) for a in RULES[i % 6])
    final = n+len(queue)
    j = n
    while queue and j < final+12*(rounds+2):
        b, writer = queue.popleft()
        if b == "1":
            if j % 6 == 5:
                tick = (ready(n)+720*writer+317 if writer is not None
                        else cutoff(n)+delay(j-final))
                hits.append((j, tick))
            queue.extend((a, None) for a in RULES[j % 6])
        j += 1
        if j == final and n % 3 == 0:
            assert "".join(a for a, _ in queue) == V*tape.count("1")
    assert sum(a == "1" for a, _ in queue) == tape.count("1")
    return j, hits


def replay(tape, *, rounds=6, full=False, backend="auto", suppress=False, late=None):
    """Check the ordinary row and optional independent one- or two-cell comparisons."""
    n = len(binary(tape))
    if rounds < 0:
        raise ValueError("negative cycle count")
    if suppress and (n % 6 or not tape.endswith("100000") or
                     tape[:-6] != "110000"*(n//6-1)):
        raise ValueError("suppression requires (110000)^k followed by 100000")
    if late is not None:
        k, a, b = late
        if k < 0 or a not in (0, 1) or b not in (0, 1):
            raise ValueError("late expects a cycle and two binary settings")
        rounds = max(rounds, k+5)
    start = cutoff(n)
    end = start+37+17*rounds
    x = encode(tape, cone=None if full else end)
    windows = [(t, 0, 10) for t in range(end+1)]

    def observe(changes=()):
        mode, history = sample(x, windows, backend, flips=changes)
        for t, j in changes:
            row = history[t]
            history[t] = row[:j]+str(1-int(row[j]))+row[j+1:]
        return mode, history, tuple(t for t, row in enumerate(history) if row[1:6] == "00001")

    mode, history, reports = observe()
    consumed, hits = source(tape, rounds)
    marks = tuple(j for j, t in hits if t <= end)
    assert reports == tuple(t for _, t in hits if t <= end)
    for i, incoming in enumerate(tape):
        assert int(history[240*(n+2+i)][0]) == 1-int(incoming)
    flag = int(history[start][7])
    _, _, traces = tables(flag)
    for t, row in enumerate(history[start:]):
        assert int(row[0]) == drive(t)[0]
        assert row[1:6] == "".join(str(c >> reduce_time(t) & 1) for c in traces)

    if suppress:
        t = ready(n)+720*(n-6)+540
        assert history[t][7] == "1" and reports[0] == start+26
        _, _, alerts = observe(((t, 7),))
        assert alerts == ()
    modified = None
    if late is not None:
        if flag:
            raise ValueError("late comparisons start in the silent terminal state")
        t = start+37+17*k
        changes = tuple(change for v, change in ((a, (t, 2)), (b, (t+1, 3))) if v)
        _, changed, modified = observe(changes)
        expected = () if a == b else tuple(s for s in range(t+1, end+1) if (s-t-1) % 17 in (5, 12))
        assert modified == tuple(s for s in reports if s < t)+expected
        if a == b:
            assert changed[t+1:] == history[t+1:]
    return Result(mode, end, consumed, reports, marks, True if suppress else None, modified)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="")
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--suppress", action="store_true")
    parser.add_argument("--late", nargs=3, type=int, metavar=("K", "A", "B"))
    parser.add_argument("--all", type=int)
    opts = parser.parse_args()
    validate()
    if opts.all is not None:
        count = 0
        for w in words(opts.all):
            replay(w, rounds=opts.rounds, full=opts.full, backend=opts.backend)
            count += 1
        print(f"{count} binary tapes checked")
    else:
        print(replay(opts.tape, rounds=opts.rounds, full=opts.full,
                     backend=opts.backend, suppress=opts.suppress, late=opts.late))


if __name__ == "__main__":
    main()
