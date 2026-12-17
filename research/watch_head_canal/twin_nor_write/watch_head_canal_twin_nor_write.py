"""Check three cyclic tag head bits and a conditional append in one 209-tick station."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan_twin import cyclic_scan_twin as twin
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS
from research.watch_head_canal.twin_nor.watch_head_canal_twin_nor import PANEL
from research.watch_head_canal.twin_nor_tag import watch_head_canal_twin_nor_tag as tag

MODES = "D01S"
FIRST = (3, 1, 0, 2)
SECOND = (0, 1, 8, 2)
DEFAULT = ("0123", "0123", "3120", "2031")


def program(modes, updates=None):
    if any(m not in MODES for m in modes):
        raise ValueError("expected a string of D,0,1,S")
    indices = tuple(MODES.index(m) for m in modes)
    if updates is None:
        updates = tuple(DEFAULT[i] for i in indices)
    if len(indices) != len(updates):
        raise ValueError("supply one pair update per mode")
    return tuple(zip(indices, (twin.table(f) for f in updates)))


def keys(i, f):
    """Both opening keys preserve all four states, so invert them before restoring."""
    p, q = FIRST[i], SECOND[i]
    live = [twin.MAPS[q][twin.MAPS[p][s]] for s in twin.TAKE]
    assert len(set(live)) == 4
    restore = tuple(twin.PLACE[f[live.index(j) if j in live else 0]] for j in range(5))
    return p, q, *twin.compile_map(restore)


def ops(code):
    for i, f in code:
        yield twin.ENTER
        yield from twin.commands(keys(i, f))
        yield twin.LEAVE


def source(k, n):
    return 41*(209*k+13*(n+1))


def origin(k, n):
    return source(k, n)+23+99*k


def board(initial, code, *, n=0, right="0", backend="auto"):
    if n < 0:
        raise ValueError("expected a nonnegative extra distance")
    k = len(code)
    a, b = twin.as_pair(twin.number(initial))
    left = "".join(str((c >> 11) & 1) for c in COLUMNS)
    count = 40*209*k
    target = (left*(count//533+1))[:count][::-1]+twin.word(PANEL, 22)
    tape = twin.control(ops(code), target, backend)
    start = 533*(n+1)+1
    assert start+len(tape) == origin(k, n)
    return Row(tape+twin.station(a, b, 1), start, left, right)


def changes(k, d, flips):
    edits = set()
    for i, pin in flips:
        if i not in range(k+1) or pin not in ("a", "b"):
            raise ValueError("select an existing station and pin a or b")
        edits.add((209*i, d-99*i+(10 if pin == "a" else 6)))
    if len(edits) != len(flips):
        raise ValueError("select distinct pins")
    return tuple(sorted(edits))


@dataclass(frozen=True)
class Block:
    tick: int
    site: int
    mode: str
    pair: str
    heads: str
    append: str
    result: str


@dataclass(frozen=True)
class Run:
    backend: str
    blocks: tuple[Block, ...]
    edits: tuple[tuple[int, int], ...]
    final: str
    tapes: tuple[str, ...]
    local: int | None
    alarm: int | None


def probes(k, d):
    for i in range(k):
        t, j = 209*i, d-99*i
        yield t, j, 11
        yield t+23, j-8, 1
        yield t+26, j-9, 1
        yield t+31, j-13, 1
        yield t+53, j-26, 6
    yield 209*k, d-99*k, 11


def decode(initial, code, d, flips, words):
    z = twin.number(initial)
    blocks = []
    for i in range(len(code)+1):
        t, j = 209*i, d-99*i
        assert next(words) == twin.station(*twin.as_pair(z), 1)
        z ^= 2*((i, "a") in flips) + ((i, "b") in flips)
        if i == len(code):
            return tuple(blocks), f"{z:02b}"
        m, f = code[i]
        heads = next(words)+next(words)+next(words)
        row = next(words)
        payload = row[5] if row[0] == "1" else ""
        want = ("", "0", "1", str(1-(z & 1)))[m]
        assert payload == want
        assert heads == {"": "000", "0": "100", "1": "010"}[want]
        w = heads
        for s in range(3):
            w = tag.advance(w, s)
        assert w == payload
        blocks.append(Block(t, j, MODES[m], f"{z:02b}", heads, payload, f"{f[z]:02b}"))
        z = f[z]


def replay(initial, modes, *, updates=None, n=0, right="0", commands=26, flips=(), backend="auto"):
    if commands < 11:
        raise ValueError("request at least 11 terminal commands")
    code = program(modes, updates)
    k = len(code)
    t, b, d = 209*k, source(k, n), origin(k, n)
    flips = tuple(flips)
    edits = changes(k, d, flips)
    x = board(initial, code, n=n, right=right, backend=backend)
    windows = list(probes(k, d))
    windows.extend((t+i, b-3, 37) for i in range(tag.time(commands)+1))
    name, words = sample(x, windows, backend, flips=edits)
    words = iter(words)
    blocks, final = decode(initial, code, d, flips, words)
    rows = list(words)
    first_row = list(rows[0])
    for tick, site in edits:
        if tick == t:
            first_row[site-b+3] = str(1-int(first_row[site-b+3]))
    rows[0] = "".join(first_row)
    w = "".join(str(1-int(c)) for c in final)+"1"
    tapes, local = tag.check(rows, w, commands)
    end = 130*t+1763+1677*n
    _, alarm = first(x, "1001", end, backend, site=-3, flips=edits, vertical=True)
    assert alarm == (end if final == "00" else None)
    return Run(name, blocks, edits, final, tapes, None if local is None else t+local, alarm)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("initial", nargs="?", default="00")
    cli.add_argument("modes", nargs="?", default="SS1")
    cli.add_argument("--update", action="append", help="override each station's default map")
    cli.add_argument("--flip", nargs=2, action="append", default=[], metavar=("ROUND", "PIN"))
    cli.add_argument("--n", type=int, default=0)
    cli.add_argument("--right", default="0")
    cli.add_argument("--commands", type=int, default=26)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    r = replay(args.initial, args.modes, updates=args.update, commands=args.commands,
               n=args.n, right=args.right, flips=[(int(k), pin) for k, pin in args.flip],
               backend=args.backend)
    print(r.backend, "edits", r.edits)
    for s in r.blocks:
        print("tick", s.tick, "site", s.site, "mode", s.mode, "pair", s.pair,
              "heads", s.heads, "append", s.append or "nothing", "result", s.result)
    print("final", r.final, "terminal tapes", " ".join(w or "empty" for w in r.tapes))
    print("local alarm", r.local, "site -3 alarm", r.alarm)
