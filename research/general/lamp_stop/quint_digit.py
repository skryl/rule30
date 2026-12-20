"""Replay the five-phase counter on one ordinary Rule 30 row.

The 12-tick down and 33-tick up adapters sample the same periodic carrier
at different slopes. A cut schedule locates the probes and the continuation.
It is not a sequence of locally distinguishable program bits.
"""
from argparse import ArgumentParser

from research.bobbin.relay import bobbin_relay_rail_twin_guard as guard
from research.bobbin.relay.bobbin_relay_rail_twin_race import MINUS, PULSE, _Compiler
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def _past(clock, ticks):
    return clock[15-ticks % 15:]+clock*(ticks//15)


OPEN = (0x171E0C2930EFE15171E0C2A4C3BF8545C760C2A4B8D40DFD2C409AFE96586407ADB3C80F5C3E527AB87CA4F5767901EBA9BC18525C760C2A2E3C18525C760,
        499, _past("212121210212020", 348))
CLOSE = (0xE844824C409A9944CF9407AB7105805261DF, 147, _past("212020212121210", 102))
DOWN = (0x1DF, 12, PULSE[:12])
UP = (0x2E3C185261DF, 48, _past("212121210212020", 33))
PHASE = (3, 4, 8, 10, 13)
LEAD = (("21200212212", "22201220"), ("0202020202020", "02021201212"),
        ("000212220212", "000202020"), ("0200122021212", "020012122012"),
        ("121212121212", "1212120002122"))


def append(cpu, r):
    """From a Turn marker to a chosen digit r, without reading the count or bit."""
    if r not in range(5):
        raise ValueError("expected a digit from zero through four")
    cpu.append(*OPEN)
    for _ in range(4-r):
        cpu.append(*DOWN)


def close(cpu, r):
    """Return from a known final digit r, retaining the quotient and inverting the bit."""
    if r not in range(5):
        raise ValueError("expected a digit from zero through four")
    for _ in range(r):
        cpu.append(*DOWN)
    cpu.append(*CLOSE)


def install(r, cuts, b, *, program="", exit_digit=None):
    """Compile a literal Guard prefix and a list of sampling cuts, independent of b."""
    if b not in (0, 1) or set(cuts)-set("+-") or set(program)-guard.CODES.keys():
        raise ValueError("expected a bit, +/- cuts, and a +/-/. Guard prefix")
    cpu = _Compiler()
    cpu.append(KEEP, 19, PULSE[:4])
    for op in program:
        for j, a in enumerate(guard.CODES[op]):
            cpu.append(guard.GUARDS[int(a)], 195, PULSE*9)
            cpu.append(MINUS, 713, PULSE*(33+j))
    append(cpu, r)
    ports = [(cpu.depth, cpu.width+3)]
    for cut in cuts:
        cpu.append(*(UP if cut == "+" else DOWN))
        ports.append((cpu.depth, cpu.width+3))
    if exit_digit is not None:
        close(cpu, exit_digit)
        ports.append((cpu.depth, cpu.width+3))
    data = f"{cpu.word:0{cpu.width}b}{int(b)}00"
    return Row(data, 1-len(data)), ports


def decode(trits):
    """External diagnostic for a complete drum trace, returning (counter, marker)."""
    for delay, q in enumerate(trits):
        i, p = divmod(delay, 15)
        if q == PULSE[-1-p]:
            continue
        if p in PHASE:
            r = PHASE.index(p)
            for b, suffix in enumerate(LEAD[r]):
                if trits.startswith(suffix, delay):
                    return 5*i+r, b
        break
    return None


def traces(row, ports, length=48, *, backend="auto"):
    """Take raw two-cell windows at each forward port, without using predicted values."""
    if length < 1:
        raise ValueError("expected a positive observation length")
    grids = [[(t+k, t+k-n+1, 2) for k in range(length)] for t, n in ports]
    windows = sorted({q for group in grids for q in group})
    engine, pairs = sample(row, windows, backend)
    trits = {q: "2" if a == "1" else b for q, (a, b) in zip(windows, pairs, strict=True)}
    return engine, ["".join(trits[q] for q in group) for group in grids]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--digit", type=int, default=4)
    cli.add_argument("--cuts", default="++---")
    cli.add_argument("--program", default="")
    cli.add_argument("--length", type=int, default=48)
    cli.add_argument("--bit", type=int, default=0)
    args = cli.parse_args()
    board, ports = install(args.digit, args.cuts, args.bit, program=args.program)
    engine, samples = traces(board, ports, args.length)
    print(engine, "tick  ray  (count, bit)  forward trits")
    for (tick, ray), trace in zip(ports, samples, strict=True):
        print(tick, ray, decode(trace), trace)
