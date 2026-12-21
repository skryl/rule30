"""A computed pulse count interrupts the alternating 17-ray controller.

The count selects a live quotient bit. The next instruction uses it and
leaves it readable. Every possible contact date is observed on one orbit.
The optional edit is a separate diagnostic at a generated tag.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return.bobbin_logic_return_tail_prime import (
    FIELDS, Q, _piece, advance,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_turn import (
    CODE, INSTRUCTION, PLATE, move,
)
from research.general.grid_revisit.grid_revisit_visit import feed
from research.general.grid_revisit.grid_revisit_visit_quad_meet import FENCE
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lookup.weighted import launch
from research.general.orbits.orbits import sample

FIELDS_USED = (1, 4, 1, 0)
TRANSFER = ("002020122012122121222202", "020212002122220122202001")
EXECUTE = ("121220212122202121222020", "212200121202001212020000")
SUFFIX = ("1220", "2122")


def split(phase, tag, u):
    """Read the selected digit and change the other three coordinates."""
    a, b, d = ((u >> j) & 1 for j in range(3))
    if phase:
        bits = (1 ^ a ^ b ^ tag, tag, 1 ^ b ^ d ^ tag)
    else:
        bits = (1-tag, 1-b, d ^ ((1-a) if b else tag))
    return (1-(b if phase else a), sum(x << j for j, x in enumerate(bits)))


def update(phase, tag, u):
    """The second instruction reads the already transferred tag."""
    if phase:
        return u ^ (2 if u % 2 == tag else 0)
    return u ^ (4 if u % 4 == 3*tag else 0)


def verify():
    """Check the two open marker histories and all instruction operands."""
    gain, size, q = 0, 0, FENCE
    for i in FIELDS_USED:
        extra, q = advance(i, q)
        gain += extra
        size += FIELDS[i][0]
    if (gain, size) != (6, 116):
        raise AssertionError("wrong clock overhead")
    for phase in range(2):
        actual = "".join(map(str, _piece(17, PLATE[phase], tuple(map(int, q)))))
        cmd = EXECUTE[phase]
        if not actual.startswith(TRANSFER[phase]+cmd+SUFFIX[phase]):
            raise AssertionError("incomplete marker")
        for index, z in enumerate(CODE):
            c, u = divmod(index, 8)
            tag, x = split(phase, c, u)
            if feed(z, TRANSFER[phase]) & 15 != CODE[8*tag+x]:
                raise AssertionError("wrong transfer")
            mixed = update(phase, tag, x)
            if (mixed != x) != (u % 2 == c and (phase == 1 or (u >> 1) % 2 == c)):
                raise AssertionError("wrong comparison")
            if feed(z, cmd) & 15 != CODE[8*c+update(phase, c, u)]:
                raise AssertionError("wrong command")
            pre = feed(z, cmd[:2])
            post = feed(z, cmd+SUFFIX[phase][:2])
            if ((pre >> 2) & 1, (post >> 2) & 1) != (1-c, 1-c):
                raise AssertionError("lost tag")
            if bool(pre & 12) != (not (c and u & 4)):
                raise AssertionError("wrong local gate")


def payload(phase, seed, width):
    """A fixed prefix followed by a register independent of the count."""
    if phase not in (0, 1) or width < 5 or not 0 <= seed < 1 << width:
        raise ValueError("need a phase bit and a register with at least five cells")
    cells = (FIELDS[i] for i in FIELDS_USED)
    prefix = "".join(f"{z:0{n}b}"[::-1] for n, z in cells)
    target = f"{PLATE[phase]:017b}"[::-1]+f"{seed:0{width}b}"[::-1]
    return prefix+unscan(Q*6, target)


@dataclass(frozen=True)
class Report:
    tick: int
    phase: int
    quotient: int
    tag: int
    operand: int
    result: int
    changed: bool
    raw: int


def replay(weights, value, phase=0, seed=14, width=64, *, diagnostic=False, backend="auto"):
    """Run two Q pulses per unit, then the two post-clock instructions."""
    weights = tuple(weights)
    v = launch(tuple(2*w for w in weights), payload(phase, seed, width))
    row = v.row(value)
    start, n = v.ticks+72, v.cut+133
    contacts = range(start, start+24*(sum(weights)+1), 24)
    dates = sorted({t+d for t in contacts for d in (0, 24, 26, 27, 48, 50)})
    windows = [(t, t-n-width+1, width) for t in dates]
    engine, raw = sample(row, windows, backend)
    data = dict(zip(dates, (int(q, 2) for q in raw)))
    k = sum(w*((value >> j) & 1) for j, w in enumerate(weights))
    t = contacts[k]
    mask = (1 << width)-1
    c, u = divmod(CODE.index(seed & 15), 8)
    for i in range(k):
        if data[contacts[i]] != seed or seed & 15 != CODE[8*c+u]:
            raise AssertionError(("lost a clock beat", i))
        seed = feed(seed, INSTRUCTION[phase]) & mask
        u = move(phase, c, u)
        phase ^= 1
    first = feed(seed, TRANSFER[phase]) & mask
    tag, x = split(phase, c, u)
    if data[t] != seed or seed & 15 != CODE[8*c+u] or data[t+24] != first:
        raise AssertionError("wrong marker")
    if first & 15 != CODE[8*tag+x]:
        raise AssertionError("wrong computed tag")

    def check(samples, edit):
        start_word, control = first ^ edit, tag ^ edit
        cmd = EXECUTE[phase]+SUFFIX[phase]
        for offset in (2, 3, 24, 26):
            if samples[t+24+offset] != feed(start_word, cmd[:offset]) & mask:
                raise AssertionError(("wrong post-marker word", offset))
        if any((samples[t+d] >> 2) & 1 != 1-control for d in (26, 50)):
            raise AssertionError("wrong selected bit")
        changed = bool((samples[t+26] ^ samples[t+27]) & 16)
        if changed != (not (control and x & 4)):
            raise AssertionError("wrong write")
        result = update(phase, control, x)
        if samples[t+48] & 15 != CODE[8*control+result]:
            raise AssertionError("wrong quotient")
        return Report(t, phase, u, control, x, result, changed, samples[t+48])

    natural = check(data, 0)
    if not diagnostic:
        return engine, natural
    _, edited = sample(row, windows, backend, flip=(t+24, t+24-n))
    return engine, check(dict(zip(dates, (int(q, 2) for q in edited))), 1)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=int, nargs="+", default=[1, 2, 4])
    parser.add_argument("--value", type=int, default=3)
    parser.add_argument("--phase", type=int, default=0)
    parser.add_argument("--seed", type=int, default=14)
    parser.add_argument("--width", type=int, default=64)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    verify()
    print(*replay(args.weights, args.value, args.phase, args.seed, args.width,
                  diagnostic=args.diagnostic, backend=args.backend))
