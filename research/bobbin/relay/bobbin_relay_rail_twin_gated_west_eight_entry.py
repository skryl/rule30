"""Unbounded separation half adder and entry into an arbitrary finite program."""

import argparse
from functools import lru_cache
from itertools import product
from subprocess import run

from research import REPO_ROOT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

from . import bobbin_relay_rail_twin_gated_west_eight_command as cmd


PRELOAD = REPO_ROOT / "preload_fast"


def scalar(drive, target):
    """Parallel time columns in the frame moving east one site per tick."""
    n = len(drive)
    mask = (1 << n)-1
    near = sum((int(c) & 1) << j for j, c in enumerate(drive))
    far = sum((int(c) >> 1) << j for j, c in enumerate(drive))
    bits = []
    for cell in reversed(target):
        x = near | far
        jump = 1
        while jump < n:
            x ^= x >> jump
            jump *= 2
        if cell == "1":
            x ^= mask
        bits.append(str(x & 1))
        near, far = x, near
    return "".join(bits[::-1])


@lru_cache(8)
def western(n, u, z, program, backend):
    """Independent of the eastern input and trailing word."""
    if n < 1:
        raise ValueError("expected positive turn count")
    width = 536*n+545*len(program)+70
    start = -9*n-width
    profile = cmd.profile(program)
    target = (profile+cmd.baseline(width)[len(profile):])[::-1]
    drive = (str((u ^ z)+2*(1-u))+str((1-z)+2*(1-u)))*(4*n)
    if backend == "python" or (backend == "auto" and not PRELOAD.is_file()):
        data = scalar(drive, target)
    else:
        out = run([PRELOAD, backend], input=f"{8*n} {drive} {target}\n",
                  text=True, check=True, capture_output=True)
        _, data = out.stdout.splitlines()
    if len(data) != width:
        raise ArithmeticError("incomplete inverse")
    period = cmd.west.PERIOD
    tail = "".join(period[(-5-start+i) % 65] for i in range(65))
    if data[:65] != tail[::-1]:
        raise ArithmeticError("absolute western background")
    return start, data, tail


def launch(n, u, v, z, program=(), w=0, backend="auto"):
    if w < 0 or any(x not in (0, 1) for x in (u, v, z)):
        raise ValueError("expected bits and a finite unsigned word")
    start, data, tail = western(n, u, z, tuple(program), backend)
    gap = f"{u ^ z}{1-u}"+"0"*(16*n-2)+f"{1-v}00000"
    return Row(data+gap+bin(w)[2:][::-1], start, tail)


def record(n, u, v, z, w):
    x = (u ^ z)+2*(1-u)+((1-v) << (16*n))+(w << (16*n+6))
    for _ in range(n):
        x = cmd.block(x)
    return x


def arithmetic(u, v, z):
    return ((u & v) ^ z)+2*(u ^ v)+16*(1-v)


def replay(n, u, v, z, program=(), w=0, backend="auto", later=16):
    if later < 0:
        raise ValueError("expected nonnegative continuation")
    x = launch(n, u, v, z, program, w, backend)
    width = 16*n+6+w.bit_length()
    windows = [(8*j, -j-3, 3) for j in range(n)]
    windows += [(8*(n+j), -n-j-70, 70+width+9*j)
                for j in range(len(program)+later+1)]
    engine, rows = sample(x, windows, backend)
    if any(a[0] == "1" or a[2] == "1" for a in rows[:n]):
        raise ArithmeticError("early marker")
    if rows[n][67] != "1" and rows[n][69] != "1":
        raise ArithmeticError("no marker")
    value = record(n, u, v, z, w)
    pins = value & 63
    if pins != arithmetic(u, v, z):
        raise ArithmeticError("half adder")
    for j, raw in enumerate(rows[n:]):
        if int(raw[70:][::-1], 2) != value:
            raise ArithmeticError(("eastern word", j))
        if j < len(program):
            if int(raw[61:70][::-1], 2) != cmd.token(program[j]):
                raise ArithmeticError(("instruction", j))
            value = cmd.transfer(program[j], value)
        else:
            if raw[:70] != cmd.west.PROFILE[::-1]:
                raise ArithmeticError(("western renewal", j))
            value = cmd.west.advance(value)
    if not program and later and int(rows[n+1][70]) != ((u ^ v) if z else (u & v)):
        raise ArithmeticError("selection")
    return engine, pins, int(rows[n+1][70]) if later else None


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n", type=int, default=24)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("n", args.n, "east", 7*args.n, "tick", 8*args.n)
    for bits in product(range(2), repeat=3):
        print(*bits, *replay(args.n, *bits, w=0x6E3, backend=args.backend), flush=True)
    demo = tuple(range(10))*2
    result = replay(args.n, 1, 0, 1, demo, 0xA5C6, args.backend, 64)
    print(result[0], "commands", len(demo), "ordinary 64")


if __name__ == "__main__":
    main()
