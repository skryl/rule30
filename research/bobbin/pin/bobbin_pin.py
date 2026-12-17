"""Run the 34-cell Rule 30 projection covering the raw birth and receiver input."""

from __future__ import annotations

from functools import cache
from itertools import product

from research.bobbin.seam.bobbin_seam import APPEND, Queue, age

RATE = 256
BIRTH = 513 * RATE
OPEN = BIRTH - 1
TRIGGER = BIRTH + 2
LINKS = TRIGGER + 130009
DUE = TRIGGER + 72 + 129 * LINKS
BASE = -10 - 3 - 31 + TRIGGER - 41 * LINKS
LOW = -13
PIN = -9
RANK = 4
PROBE = 1 << (PIN - LOW)
HEADER = int("".join(APPEND)[::-1], 2)
PAIR = tuple(product((0, 1), repeat=2))


def point(t: int, i: int) -> int:
    return t + i - BASE


def step(word: int) -> int:
    """The bit at moving i advances by XOR with the OR at i+1 and i+2."""
    return word ^ ((word >> 1) | (word >> 2))


def walk(word: int, t: int) -> int:
    for _ in range(t):
        word = step(word)
    return word


def stage(a: int, b: int) -> int:
    """Sites -13 through 20 one tick before birth. Only -8 and -7 are inputs."""
    east = 401538305 + 2 * (1 - a) + 4 * (1 - b)
    return 8 + 16 * east


@cache
def initial(a: int, b: int) -> int:
    """Recover only the initial 34 leading cells via their verified finite cycle."""
    x = stage(a, b)
    period = 131072
    if walk(x, period) != x:
        raise AssertionError("leading period mismatch")
    return walk(x, (-OPEN) % period)


def launch(a: int, b: int, i: int) -> tuple[int, Queue]:
    """Ordinary binary queue and reader delay. Stop at the first empty tape."""
    start = f"{a}{b}0"
    q = Queue(0, start)
    j = 0
    while q.bits and j < i:
        q = q.step()
        j += 1
    return RATE * (age(j, q.bits) - age(0, start)), q


def actuator(bits: int) -> int:
    """The receiver tests the two leading arrival cells after two raw updates."""
    return walk(bits, 2) & 1


def main() -> None:
    print("input    operands    birth    contact    contact after flip    empty tick")
    for a, b in PAIR:
        y = walk(initial(a, b), OPEN)
        assert y == stage(a, b)
        z = step(y)
        contact = actuator(z)
        assert contact == (a & b)
        t, q = launch(a, b, 120)
        print(f"{a}{b}       {(y >> 5) & 1}{(y >> 6) & 1}          "
              f"{int(bool(z & PROBE))}        {contact}          "
              f"{actuator(z ^ PROBE)}                     {t if not q.bits else 'unseen'}")
    print("Birth location", point(BIRTH, PIN), "at tick", BIRTH)
    print("Receiver location", point(TRIGGER, LOW), "at tick", TRIGGER)
    print("Lean proves first 01 at tick", DUE, "for a zero contact and silence for one.")


if __name__ == "__main__":
    main()
