"""Three positive point deliveries at lag 10 + 8*n on the −18/39 lane."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.drum.mirror.drum_mirror import reads, writes
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


SEED = 1419091150249035677
HOLD = 328965
ENTRY = (133180, 86381, 355247, 284273, 501881, 134126, 83541) + (HOLD,)*18
LEAVE = (468545, 361143, 428749, 417802, 433263, 157457, 124881, 94530,
         433574, 273666, 461606, 162099, 64942, 43741, 480412, 154604,
         254386, 163672, 198196, 433823, 464183, 470771, 176856)
MEMORY = (107286431, 18963071, 187516319, 147578079, 57700255,
          243666047, 148325791, 43916511)


def lag(n):
    if n < 0:
        raise ValueError("expected a nonnegative extension")
    return 10+8*n


def commands(n):
    lag(n)
    return ENTRY + (HOLD,)*(24*n) + LEAVE


@lru_cache(maxsize=8)
def west(n, backend="auto"):
    """Recover a finite common strip by left-permutive inversion."""
    script = commands(n)
    terminal = 0
    for q in script:
        terminal = _evolve((terminal << 19) | q, 13)
    target = f"{terminal:0{19*len(script)}b}"[::-1]
    return inverse(13*len(script), target, backend)


def install(n, backend="auto", left="0", right="0"):
    tape = west(n, backend)
    return Row(tape + f"{SEED:0203b}"[::-1], -7-len(tape), left, right)


def replay(word, n=0, backend="auto", left="0", right="0"):
    if len(binary(word)) != 3:
        raise ValueError("expected three bits")
    row = install(n, backend, left, right)
    changes = []
    for loc, b in zip(writes(), word):
        _, (old,) = sample(row, [loc], backend, flips=changes)
        if old != b:
            changes.append(loc[:2])
    script = commands(n)
    tape = [(13*r, -26-6*r, 19) for r in range(len(script))]
    checks = [(13*r, -7-6*r, 28) for r in range(25, 26+24*n, 8)]
    arrivals = reads(lag(n))
    windows = sorted(writes() + tape + checks + arrivals)
    name, data = sample(row, windows, backend, flips=changes)
    got = dict(zip(windows, data))
    sent = "".join(str(int(got[w]) ^ int(w[:2] in changes)) for w in writes())
    received = "".join(got[w] for w in arrivals)
    memory = MEMORY[int(word[::-1], 2)]
    if sent != word or received != word:
        raise AssertionError((word, n, sent, received))
    for loc, q in zip(tape, script):
        if int(got[loc][::-1], 2) != q:
            raise AssertionError(("incorrect command", loc))
    for loc in checks:
        if int(got[loc][::-1], 2) != memory:
            raise AssertionError(("incorrect register", loc))
    return name, sent, received, memory, len(checks), changes


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--n", type=int, default=0)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("write", writes())
    print("read ", reads(lag(args.n)))
    print("backend, sent, received, register, checks, flips")
    print(replay(args.word, args.n, args.backend))
