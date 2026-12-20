"""Read the generated request on one untouched orbit and a changed copy."""
from __future__ import annotations

from itertools import product

from research.bobbin.relay.bobbin_relay_four import transfer
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def literal(bit: int) -> int:
    return 0x19A60300C0 | (bit << 27)


def memory(c: int) -> int:
    return 0x3476180600 | (c << 23)


def request(a: int, b: int) -> int:
    return 0x334C048140 | (a << 25) | (b << 19)


def signature(data: int, sent: int) -> tuple[int, ...]:
    return tuple(2*data + y for y in (0, 1, 0, 1, sent))


def check_codes():
    """Check all five inputs to each of the eight general masks."""
    for c in range(2):
        assert transfer(literal(c), 42) == signature(c, c)
        assert transfer(memory(c), 43) == signature(c, 1)
    for a, b in product(range(2), repeat=2):
        assert transfer(request(a, b), 43) == signature(1, a | b)


def demo(c: int, a: int, b: int) -> str:
    """A separate finite layout with a 256-tick return."""
    word = 0xA600 | (c << 7) | (a << 20) | (b << 17)
    return f"{word:021b}"[::-1]


def replay(c: int, a: int, b: int, *, flip: bool = False, backend: str = "auto"):
    """Sites increase from left to right, including the five output gates."""
    windows = []
    for t in (0, 256):
        windows += [(t+2, t+6, 1), (t+252, t+252, 5),
                    (t+255, t+259, 1), (t+256, t+256, 21)]
    name, raw = sample(Row(demo(c, a, b)), windows, backend,
                       flip=(256, 256+7) if flip else None)
    y = 1-(a & b)
    for i, d in enumerate((c, c ^ flip)):
        bits = (d & y, d ^ y, 1-(d | y), d & (1-y), y)
        gates = "".join(map(str, bits))
        assert raw[4*i:4*i+4] == [str(d), gates, str(d), demo(d, a, b)]
    return name, raw


if __name__ == "__main__":
    check_codes()
    print(" c a b   original  replay  after changing c at t=256")
    for c, a, b in product(range(2), repeat=3):
        backend, plain = replay(c, a, b)
        _, trial = replay(c, a, b, flip=True)
        print(f" {c} {a} {b}     {plain[1]}   {plain[5]}  {trial[5]}")
    print(f"Rule 30 backend {backend}")
