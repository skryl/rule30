"""A changed count drives literal Rule 30 gates and a periodic west-moving output."""

from argparse import ArgumentParser
from functools import lru_cache
from subprocess import run
from typing import NamedTuple

from research import REPO_ROOT
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_bank as bank
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_return as pair
from research.bobbin.relay.bobbin_relay_rail_count import previous_mask
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


MASK = 0xFC9B460, 0xC1F9368, 0xD183F26, 0x4DA307E
# Public alignment and compact (front, rear, first-stage, second-stage) samples.
# 155*K + 189*M + 696 = base + i + j. Both layouts use 2*release = 20 mod 28.
EXAMPLES = {
    696: ((0, 0, 0, 0),),
    1228: ((1, 0, 1, 2), (1, 87, 4, 0), (2, 86, 4, 0), (3, 85, 4, 0)),
}
PROGRAMS = (
    ((0, 1),),
    ((0, 0), (0, 1), (0, 1), (0, 0), (0, 1), (0, 1)),
    ((0, 1), (0, 1), (1, 0), (0, 1), (1, 1), (0, 0)),
)


def date(base):
    return 28 + 15*base


def band(p, i):
    return MASK[p % 4] >> (i % 28) & 1


def panel(t, program, width):
    """A literal instruction enters by its two operands. No accumulator is used."""
    phase = f"{MASK[(t+len(program)) % 4]:028b}"
    x = int((phase*((width+27)//28))[-width:], 2)
    for a, b in reversed(program):
        x = previous_mask(x << 2 | (b ^ a) << 1 | a, width)
    return x


@lru_cache(maxsize=8)
def stock(base, program, backend="auto"):
    """A finite common western patch, followed by the aligned exterior."""
    t = date(base)
    if 2*t % 28 != 20:
        raise ValueError("wrong western phase")
    n = 48*(t+len(program))+28
    target = panel(t, program, n)
    trace = bank.PULSE[2:]+bank.PULSE*(1+base)
    assert len(trace) == t
    # The native inverse expects boundary pairs, in chronological order.
    drive = trace.translate(str.maketrans("012", "023"))
    result = run([REPO_ROOT / "preload_fast", backend],
                 input=f"{t} {drive} {target:0{n}b}\n",
                 check=True, capture_output=True, text=True)
    _, data = result.stdout.splitlines()
    exterior = "".join(str(band(0, q+20)) for q in range(n, n+28))
    if len(data) != n or data[:28] != exterior[::-1]:
        raise AssertionError("wrong phase at the western join")
    return data, exterior


def launch(base, index, guard, program, *, backend="auto"):
    i, j, k, m = EXAMPLES[base][index]
    if 155*k+189*m+696 != base+i+j:
        raise ValueError("wrong compact alignment")
    old = pair.launch(k, m, 23*k+10+30*m-j, 1, guard, backend=backend)
    data, outer = stock(base, program, backend)
    return Row(data+old.data[51:], -907-len(data), outer)


class Result(NamedTuple):
    backend: str
    release: int
    site: int
    pulse: str
    trace: str
    recurring: str


def observe(row, base, program, *, count=64, rearms=3, backend="auto"):
    t, n = date(base), len(program)
    # The incoming operand and the destination are at physical sites
    # u and u-1. Gate controls are read at u-1 and u-2 before that tick.
    data = [(t+s, t-909-s, 3) for s in range(n+count+1)]
    front = [(t+15*r, t+15*r-907, 1) for r in range(rearms+1)]
    requests = sorted(data+front)
    used, raw = sample(row, requests, backend=backend)
    rows = dict(zip(requests, raw))
    got = [tuple(map(int, rows[r])) for r in data]
    for s, ((b, a, current), following) in enumerate(zip(got, got[1:])):
        if s < n:
            if (a, b) != program[s]:
                raise AssertionError("different literal command")
        elif (a, b) != (0, band(t+s, 1)):
            raise AssertionError("wrong periodic controls")
        if following[2] != b ^ (a | current):
            raise AssertionError("controller update disagrees with direct Rule 30")
    pulses = "".join(rows[r] for r in front)
    ladder = "".join(str(w[2]) for w in got)
    echo = ladder[n:]
    if echo[4:] != echo[:-4]:
        raise AssertionError("missing four-tick return")
    return Result(used, t, t-907, pulses, ladder[:n+1], echo[:8])


def verify(base, index, guard, program, *, count=64, backend="auto"):
    row = launch(base, index, guard, program, backend=backend)
    result = observe(row, base, program, count=count, backend=backend)
    i, j, _, _ = EXAMPLES[base][index]
    z = i-int(j != 0)
    if not result.pulse.startswith("1"*z+"0"):
        raise AssertionError("lost changed count")
    if int(result.trace[0]) != (z != 0):
        raise AssertionError("wrong activation")
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="additional programs, phases and both guards")
    args = parser.parse_args()
    runs = 0
    for base in (EXAMPLES if args.full else [1228]):
        for program in (PROGRAMS if args.full else PROGRAMS[:1]):
            for g in range(2 if args.full else 1):
                for i in range(len(EXAMPLES[base])):
                    ans = verify(base, i, g, program, count=2048)
                    if not g:
                        print(base, i, len(program), ans, flush=True)
                    runs += 1
    print(runs, "ordinary forward orbits")


if __name__ == "__main__":
    main()
