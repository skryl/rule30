"""Moving Rule 30 samples from the two-bit reference, plus raw CTS checks.

A rank-r tap is periodic in age with period 2**(r+1). We exploit this
only for the physical replay. The CTS loop is separate and has no ages.
"""

from functools import lru_cache
from typing import NamedTuple

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import binary

LEVELS = (1, 4, 7, 10, 13, 14)
MARKERS = (0, 2, 18, 146, 1170, 9362)
MASK = (1 << 128) - 1


def walk(row, steps):
    """Bit j is the moving site -j. Higher bits cannot affect lower bits."""
    for _ in range(steps):
        row = (row ^ ((row << 1) | (row << 2))) & MASK
    return row


@lru_cache(maxsize=128)
def distance(rank):
    if not 0 <= rank <= 20:
        raise ValueError("this small replay only computes ranks 0 through 20")
    difference = walk(3, 1 << rank) ^ 3
    if not difference:
        raise ArithmeticError("need a wider moving band")
    return (difference & -difference).bit_length()-1


@lru_cache(maxsize=128)
def bias(k, precision):
    """Omit higher calibration steps only when inspecting lower ranks."""
    a = 16385
    for r, marker in zip(LEVELS, MARKERS):
        rank = 3*k+r
        if rank >= precision:
            break
        t = ((a+marker) << (3*k)) % (2 << rank)
        if (walk(3, t) >> distance(rank)) & 1:
            a += 1 << r
    return a


def code(payload, tape):
    c = 0
    for b in reversed(binary(payload)):
        c = 4+2*int(b)+8*c
    c <<= 15
    for b in reversed(binary(tape)):
        c = 2+16384*int(b)+8*c
    return c


def age(k, payload, tape, precision):
    return (bias(k, precision)+code(payload, tape)) << (3*k)


def transit(k, payload, size, b, written, precision):
    low = 8*bias(k+1, precision)-bias(k, precision)-2-16384*b
    change = code(payload, written)-code(payload, "")
    return (low+(change << (3*size))) << (3*k)


class Reading(NamedTuple):
    k: int
    size: int
    marks: str
    head: int
    residue: int


def replay(payload, tape, depth, *, countdown=False):
    """Real Rule 30 moving samples, with elapsed times reduced by periods.

    The special countdown demonstration starts on four zeros at address
    zero. There all heads are known to be low, so only presence bits are
    needed. It is a fresh preparation, separate from the encoded input.
    """
    rules = track(payload).program.rules
    if depth < 0 or (countdown and (tape != '0000' or depth != 4)):
        raise ValueError("expected a nonnegative depth or a four-zero countdown")
    precision = 14 if countdown else 3*depth+15
    distance(precision-1)
    period = 1 << precision
    size = len(tape)
    residue = age(0, payload, tape, precision) % period
    row = walk(3, residue)
    for k in range(depth+1):
        span = 5-k if countdown else 5
        pins = ''.join(str((row >> distance(3*k+LEVELS[i])) & 1) for i in range(span))
        b = 0 if '0' in pins else (row >> distance(3*k+14)) & 1
        yield Reading(k, size, pins, b, residue)
        if k == depth or pins[0] == '0':
            break
        written = rules[k % 8] if b else ''
        dt = transit(k, payload, size, b, written, precision) % period
        size += len(written)-1
        row = walk(row, dt)
        residue = (residue+dt) % period


def source(payload, word, steps):
    """Check the four-zero guard at every literal source command."""
    program = track(payload).program
    for k, (_, tape) in enumerate(program.states(encode(word), steps)):
        if '1' in tape[-4:]:
            raise AssertionError((k, tape))
        yield tape


def main():
    for word in ("0", "1"):
        print("encoded source prefix", word)
        for reading in replay("10", encode(word), 2):
            print(reading)
    print("fresh four-zero countdown at moving site", -distance(13))
    for reading in replay("", "0000", 4, countdown=True):
        print(reading)
    states = list(source("10", "1", 60))
    if not states[-1]:
        print("raw CTS final five visits", list(enumerate(states[-5:], len(states)-5)))


if __name__ == '__main__':
    main()
