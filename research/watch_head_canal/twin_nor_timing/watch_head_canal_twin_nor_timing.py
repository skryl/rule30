"""Change the timing or existence of a tag halt at two live cells after a long fill."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import chain

from research.cyclic.scan_trip import cyclic_scan_trip as trip
from research.cyclic.scan_twin import cyclic_scan_twin as twin
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.twin_nor_write import watch_head_canal_twin_nor_write as write
from research.watch_head_canal.twin_nor_tag.watch_head_canal_twin_nor_tag import advance
from research.watch_head_canal.twin_nor_fifo.watch_head_canal_twin_nor_fifo import letter, pair
from research.watch_head_canal.twin_nor_dial.watch_head_canal_twin_nor_dial import observe, Readings


def source(n, bits):
    return "100"*(3*n)+letter(bits[0])+"010"+letter(bits[1])+"100"


def program(n):
    if n < 0:
        raise ValueError("expected a nonnegative drain length")
    return write.program("0"*(3*n)+"S1S0"+"D"*n,
                         ("0123",)*(3*n)+("2031", "0123", "2031", "3210")+("0123",)*n)


def layout(k, m):
    if m < 0:
        raise ValueError("expected a nonnegative extra distance")
    t = 209*k
    s = t+164
    links = s % 34+8*(s//34)+8+26*(m+1)+15
    return t, links, 41*links, 41*links+95+99*k


def seed(initial, code, *, m=0, right="0", backend="auto"):
    a, b = twin.as_pair(twin.number(initial))
    t, _, d, j = layout(len(code), m)
    count = d-t-164
    target = (trip.FIELD*(1+count//533))[:count][::-1]+trip.word(trip.BASE, 21)
    prep = trip.preload(target, 16, tuple(map(int, trip.PAIRS)), backend)+trip.word(trip.FINAL, 22)
    tape = twin.control(chain(write.ops(code), trip.ops(())), prep, backend)
    assert len(tape) == j-1
    return Row(tape+twin.station(a, b, 1), 1, trip.LEFT, right)


@dataclass(frozen=True)
class Run:
    blocks: tuple[write.Block, ...]
    edits: tuple[tuple[int, int], ...]
    outlet: Readings
    initial: str
    generated: str
    stop: int | None


def replay(n, bits, *, replace=None, m=0, commands=26, right="0", backend="auto"):
    for v in (bits, replace):
        if v is not None and (len(v) != 2 or set(v)-{"0", "1"}):
            raise ValueError("supply the timing and enable bits")
    code = program(n)
    x = seed(pair(bits), code, m=m, right=right, backend=backend)
    t, links, d, j = layout(len(code), m)
    commit = 3*n+3
    target = bits if replace is None else replace
    flips = tuple((commit, pin) for pin, a, b in zip("ba", bits, target) if a != b)
    edits = write.changes(len(code), j, flips)
    _, words = sample(x, write.probes(len(code), j), backend, flips=edits)
    blocks, final = write.decode(pair(bits), code, j, flips, iter(words))
    g = observe(x, t, d, links, final, edits, commands, backend)
    w = source(n, bits)
    for i, block in enumerate(blocks):
        if i == commit:
            assert w == "100"+"0"*(3*n)+bits[0]+"1"+bits[1]
            assert blocks[i-1].result == bits[::-1] and block.pair == target[::-1]
            w = w[:-3]+target[0]+"1"+target[1]
        assert w.startswith(block.heads)
        u = w[3:]
        for k in range(3):
            w = advance(w, 3*i+k)
        assert w == u+block.append
        if i == commit:
            generated = w
            assert w == "0"*(3*n)+target[0]+"1"+target[1]+"0"
        if i >= commit:
            assert block.result == pair(target)
    for i, tape in enumerate(g.tapes):
        assert w == tape
        if w:
            w = advance(w, 3*len(code)+i)
    stop = 3*len(code)+len(g.tapes)-1 if not w else None
    assert stop == (12*n+23+3*int(target[0]) if target[1] == "1" else None)
    return Run(blocks, edits, g, source(n, bits), generated, stop)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int, nargs="?", default=1)
    cli.add_argument("bits", nargs="?", default="01")
    cli.add_argument("--replace", metavar="AB", help="change the timing and enable at commit")
    cli.add_argument("--m", type=int, default=0)
    cli.add_argument("--right", default="0")
    cli.add_argument("--commands", type=int, default=26)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    r = replay(args.n, args.bits, replace=args.replace, m=args.m, commands=args.commands,
               right=args.right, backend=args.backend)
    print(r.outlet.backend, "edits", r.edits, "initial tape", r.initial)
    for i, block in enumerate(r.blocks):
        print("tick", block.tick, "origin", block.site, "command", 3*i, "heads", block.heads,
              "append", block.append or "nothing", "result", block.result)
    print("fully generated tape", r.generated)
    print("terminal tapes", " ".join(w or "empty" for w in r.outlet.tapes))
    print("empty command", r.stop, "local alarm", r.outlet.local, "site -3 alarm", r.outlet.absolute)
