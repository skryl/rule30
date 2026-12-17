"""Read both generated letters after an arbitrary number of generated zero triples."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.watch_head_canal.twin_nor_write import watch_head_canal_twin_nor_write as write
from research.watch_head_canal.twin_nor_tag.watch_head_canal_twin_nor_tag import advance


def letter(a):
    return "010" if a == "1" else "100"


def source(n, bits):
    return "100"*(3*n)+"".join(letter(a) for a in bits+"1")


def modes(n):
    return "0"*(3*n)+"SS1"+"D"*n


def pair(bits):
    return "".join(str(1-int(c)) for c in bits[::-1])


@dataclass(frozen=True)
class Run:
    orbit: write.Run
    initial: str
    pending: str
    updated: str
    generated: str
    halt_command: int | None


def replay(n, bits, *, replace=None, m=0, commands=26, right="0", backend="auto"):
    if n < 0:
        raise ValueError("expected a nonnegative drain length")
    for v in (bits, replace):
        if v is not None and (len(v) != 2 or set(v)-{"0", "1"}):
            raise ValueError("supply two bits in consumption order")
    j = 3*n+2
    target = bits if replace is None else replace
    edits = tuple((j, p) for p, a, b in zip("ba", bits, target) if a != b)
    r = write.replay(pair(bits), modes(n), n=m, flips=edits, commands=commands,
                     right=right, backend=backend)
    w = source(n, bits)
    for i, block in enumerate(r.blocks):
        if i == j:
            pending = w
            assert pending == "010"+"0"*(3*n)+bits
            assert r.blocks[i-1].result == bits[::-1]
            assert block.pair == target[::-1]
            w = updated = pending[:-2]+target
        assert w.startswith(block.heads)
        u = w[3:]
        for k in range(3):
            w = advance(w, 3*i+k)
        assert w == u+block.append
        if i == j:
            generated = w
            assert w == "0"*(3*n)+target+"1"
        if i >= j:
            assert block.result == pair(target)[::-1]
    assert w == r.tapes[0]
    for i, expected in enumerate(r.tapes):
        assert w == expected
        if w:
            w = advance(w, 3*len(r.blocks)+i)
    halted = 3*len(r.blocks)+len(r.tapes)-1 if not w else None
    assert halted == (12*n+20 if target == "11" else None)
    return Run(r, source(n, bits), pending, updated, generated, halted)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int, nargs="?", default=1)
    cli.add_argument("bits", nargs="?", default="11")
    cli.add_argument("--replace", metavar="AB", help="overwrite the two generated bits at commit")
    cli.add_argument("--m", type=int, default=0, help="extra groups of westward relays")
    cli.add_argument("--right", default="0")
    cli.add_argument("--commands", type=int, default=26)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    r = replay(args.n, args.bits, replace=args.replace, m=args.m, commands=args.commands,
               right=args.right, backend=args.backend)
    print(r.orbit.backend, "edits", r.orbit.edits, "initial tape", r.initial)
    for i, block in enumerate(r.orbit.blocks):
        print("tick", block.tick, "origin", block.site, "command", 3*i, "heads", block.heads,
              "append", block.append or "nothing", "result", block.result)
    print("at commit", r.pending, "after any edit", r.updated)
    print("fully generated tape", r.generated)
    print("terminal tapes", " ".join(w or "empty" for w in r.orbit.tapes))
    print("empty command", r.halt_command, "local alarm", r.orbit.local,
          "site -3 alarm", r.orbit.alarm)
