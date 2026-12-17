"""Bobbin's two raw moving taps and a phase-alias counterexample."""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, TABLE, load
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.lane.watch_head_canal_lane import digits
from research.watch_head_canal.needle.watch_head_canal_needle import walk

SEED, PERIOD, SPACE = 0x181103, 256, 104
RAW = "".join(TABLE)


def age(k, tape):
    body = sum((4+2*int(bit)) << (3*i) for i, bit in enumerate(tape))
    return (body+1) << (3*k)


@lru_cache(maxsize=256)
def frame(n):
    """Exact at every site >= -SPACE. The triangular moving rule needs only the east."""
    return walk(SEED << SPACE, 1+PERIOD*n)


@lru_cache(maxsize=80)
def tap(j):
    change = frame(1 << j) ^ frame(0)
    if not change:
        raise ValueError("increase SPACE to include a deeper tap")
    return change.bit_length()-1-SPACE


@lru_cache(maxsize=80)
def offset(n):
    if not n:
        return 0
    t = offset(n-1)
    k = (n-1)//3
    high = frame(t+(1 << (3*k))) >> (SPACE+tap(n)) & 1
    return t+(high << n)


def witness(n, k, tape):
    if 3*k+1 >= n:
        raise ValueError("address outside the normalized horizon")
    # The two taps repeat after 2^(3k+3) strobes in this frame.
    period = 1 << (3*k+3)
    t = (offset(n)+age(k, tape)) % period
    y = frame(t)
    pair = tuple(y >> (SPACE+tap(3*k+i)) & 1 for i in (1, 2))
    if (pair == (0, 0)) != (not tape) or (tape and pair[0] != int(tape[0])):
        raise AssertionError(("wrong contact", k, tape, pair))
    return pair


def sequence(bits, steps):
    if not 1 <= steps <= 4:
        raise ValueError("small replay displays one through four launches")
    w = load(bits)
    n = 3*steps-1
    states = list(SOURCE.states(w, steps-1))
    for k in range(steps):
        tape = states[k][1] if k < len(states) else ""
        tick = PERIOD*(age(k, tape)-age(0, w))
        yield tick, tape, witness(n, k, tape)


def direct(backend="auto"):
    """A short exact full-cone run, starting with the single terminator."""
    n = 5
    tests = []
    for k, (_, tape, pair) in enumerate(sequence("", 2)):
        t = 1+PERIOD*(offset(n)+age(k, tape))
        for j, value in enumerate(pair):
            tests.append(((t, t+tap(3*k+1+j), 1), str(value)))
    engine, raw = sample(Row(digits(SEED, 21)), [r for r, _ in tests], backend)
    if raw != [v for _, v in tests]:
        raise AssertionError((raw, tests))
    return engine, raw


def collision(k):
    """XX0 is empty from 23. YY0 stays live. The frames coincide after translation."""
    if k < 23:
        raise ValueError("expected address 23 or later")
    absolute = 1 << (3*k)
    times = tuple(PERIOD*(absolute-age(0, load(bits))) for bits in ("00", "11"))
    return times


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="01", help="X=0, Y=1")
    parser.add_argument("--steps", default=3, type=int, choices=range(1, 5))
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    print("single terminator", direct(args.backend))
    print("offset", offset(3*args.steps-1))
    for k, (t, w, pair) in enumerate(sequence(args.bits, args.steps)):
        print(k, t, w or "empty", pair)
    print("XX0 true and YY0 false candidate times", collision(23))


if __name__ == "__main__":
    main()
