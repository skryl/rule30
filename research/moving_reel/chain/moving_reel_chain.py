"""Initialize a generated Rule 110 triple, then carry each answer in five ticks."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import SPIN, compile_table, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.contact.moving_reel_contact import KEY, RECODE, SITE, TICK
from research.moving_reel.sweep.moving_reel_sweep import block, pairs, rail
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

FIELD = "10000110010111"
STOCK = "01010110100100111011"


def command(u, v):
    return 223 ^ (2*u+v)


def tail(values, length):
    end = len(values)-length
    return values[max(0, end):]


def literal_tape(program, backend, extra=0):
    """The final profile supplies the pair 11 indefinitely."""
    x = 0
    for u, v in program:
        x = _evolve((x << 8) | command(u, v), 5)
    west = (FIELD*((extra+13)//14))[:max(0, extra-len(STOCK))][::-1]
    base = west + tail(STOCK, extra)
    if not program:
        return base
    return preload(base+word(x, 8*len(program)), 5*len(program), (0,), backend)


def input_pair(digits):
    if len(binary(digits)) != 2:
        raise ValueError("supply pair commands such as 01 or 11")
    return tuple(map(int, digits))


def encoded(a, b, c):
    return f"{c}{1-b}{1-a}"


@lru_cache(maxsize=4)
def lower(b, c, d, e, program, backend, full):
    phase = c ^ e
    fs = block(b, c, d) + block(c, d, e)[:-1] + (RECODE[phase],)
    qs = tuple(q for f in fs for command_list, _ in compile_table(f) for q in command_list)
    # The period-14 field is forced below this proven cutoff.
    limit = 47593+3*len(program)+17*(TICK+5*len(program))
    extra = limit-(TICK-SITE)-8*len(program) if full else 20
    y = literal_tape(program, backend, extra)
    if y[-4:] != "1011":
        raise AssertionError("missing four-bit header")
    q = KEY[phase]
    border = tuple(_evolve(q, t) & 3 for t in range(15))
    outlet = preload(y[:-4], 15, border, backend)+word(q, 25)
    tape = load(qs+(SPIN, SPIN), outlet, backend)
    return preload(tape, 80, pairs(), backend)


def board(bits, program=(), backend="auto", *, full=True):
    if len(binary(bits)) != 5:
        raise ValueError("supply five input letters")
    a, b, c, d, e = map(int, bits)
    tape = lower(b, c, d, e, tuple(program), backend, full)
    start = -114-len(tape)
    left = "".join(FIELD[(12-start+i)%14] for i in range(1, 15)) if full else "0"
    return Row(tape+rail(a, b, c), start, left=left)

def replay(bits, program=(), count=20, backend="auto", *, assign=None, full=False):
    """Use a finite prefix for quick checks or the proven common periodic tail."""
    if count < 1:
        raise ValueError("request at least one reading")
    program = tuple(program)
    if not full:
        program += ((1, 1),)*max(0, count-len(program))
    row = board(bits, program, backend, full=full)
    a, b, c = (rule(*map(int, bits[i:i+3])) for i in range(3))
    if assign is not None and len(binary(assign)) != 3:
        raise ValueError("supply three replacement digits")
    flips, windows, expected = [], [], []
    for k in range(count):
        u, v = program[k] if k < len(program) else (1, 1)
        tick, site = TICK+5*k, SITE-3*k
        windows.append((tick, site-8, 11))
        expected.append(word(command(u, v), 8)+encoded(a, b, c))
        if not k and assign is not None:
            flips = [(tick, site+2-j) for j, w in enumerate((a, b, c)) if w != int(assign[j])]
            a, b, c = map(int, assign)
        windows.append((tick+4, site, 1))
        a, b, c = rule(a, b, c), u, v
        expected.append(str(a))
    mode, observed = sample(row, windows, backend, flips=flips)
    if observed != expected:
        raise AssertionError(next((w, f, g) for w, f, g in zip(windows, expected, observed)
                                  if f != g))
    return mode, "".join(observed[1::2])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("program", nargs="*", type=input_pair)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--count", type=int, default=20)
    parser.add_argument("--assign")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(*replay(args.bits, args.program, args.count, args.backend,
                  assign=args.assign, full=args.full))


if __name__ == "__main__":
    main()
