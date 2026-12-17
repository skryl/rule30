"""Independently replay the nine-slot source, tap certificates and local sender."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.queue_dial.train.queue_dial_train import phase
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

TABLE = ("0", "1", "1111", "0", "1", "01", "1", "0", "0")
MASKS = tuple(f"{i:03b}" for i in range(8))
PERIOD = 208
HORIZON = 102133200
LINKS = HORIZON+15
STOCK = 0x1AFB7AF72E863E6E22F16
PINS = ((24, 17), (30, 14), (41, 9))


class Run(NamedTuple):
    tape: str
    generated: str
    tick: int
    halt: int | None
    cycle: int | None


def source(mask):
    """Consume the tape until it drains or the full phase and tape recur."""
    if mask not in MASKS:
        raise ValueError("expected three binary votes")
    a, b, c = map(int, mask)
    word = tape = f"{1-c}{c}1{b}{1-b}1{1-a}{a}"
    seen = {}
    t = 0
    while word and (t % len(TABLE), word) not in seen:
        slot = t % len(TABLE)
        seen[slot, word] = t
        if t == 2 and word != tape[2:]+str(c):
            raise AssertionError("first generation")
        if t == 5 and word != tape[5:]+f"{c}1111{1-b}":
            raise AssertionError("second generation")
        if t == 8:
            generated = word
            if word != f"{c}1111{1-b}01{1-a}":
                raise AssertionError("third generation")
            tick = PERIOD*(age(8, word)-age(0, tape))
            if tick + PERIOD*(131200*a+16368*b+510*(1-c)) != HORIZON:
                raise AssertionError("launch timing")
        word = word[1:]+(TABLE[slot] if word[0] == "1" else "")
        t += 1
    if t <= 8:
        raise AssertionError("premature termination")
    if word:
        return Run(tape, generated, tick, None, t-seen[t % len(TABLE), word])
    return Run(tape, generated, tick, t, None)


def code(mask):
    z = STOCK
    for (pin, _), bit in zip(PINS, mask, strict=True):
        z ^= int(bit) << (pin-1)
    return z


def taps():
    """Simulate the eastward ray with scalar packed integers."""
    header = int("".join(TABLE)[::-1], 2)
    if walk(header, 16) != header:
        raise AssertionError("header period")
    for mask in MASKS:
        z = code(mask)
        if z >> 70 != header:
            raise AssertionError("missing table")
        for pin, rank in PINS:
            x = z >> (pin-1)
            if walk(x, 16 << rank) != x ^ 1:
                raise AssertionError((mask, pin, rank))


def replay(backend="auto"):
    """Rebase d to zero and resume from launch 8, without any edits."""
    for mask in MASKS:
        result = source(mask)
        row = Row(f"{code(mask):b}"[::-1], 1, phase(11))
        expected = [int(result.generated[k]) for k in (8, 5, 0)]
        if [row[pin] for pin, _ in PINS] != expected:
            raise AssertionError("misplaced symbol")
        take = [(t, 0, 2) for t in range(354)]+[(353, 1, 11)]
        name, samples = sample(row, take, backend)
        pairs, lock = samples[:-1], samples[-1]
        _, (pulse,) = sample(row, [(285, -41, 17)], backend)
        if result.halt is not None:
            if pairs.index("01") != 156 or int(pulse[::-1], 2) != 2*PACKET:
                raise AssertionError("packet missing")
        elif "01" in pairs or int(lock[::-1], 2) not in SAFE:
            raise AssertionError("lock missing")
        for i, (pin, _) in enumerate(PINS):
            other = MASKS[int(mask, 2) ^ (4 >> i)]
            if code(mask) ^ code(other) != 1 << (pin-1):
                raise AssertionError("diagnostic copy")
    return name


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for mask in MASKS:
        print(mask, source(mask))
    taps()
    print(f"{replay(args.backend)} replayed all eight senders")
