"""Find a first differing high digit by a single local walk after the alert."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_bank as bank
from research.general.orbits.orbits import sample


# Five bits, low bit first in the direction of the walk (west).
KEY = ((18, 27, 20, 0, 22, 4, 31, 21, 21, 21, 21),
       (30, 11, 21, 6, 17, 4, 18, 30, 19, 10, 10))


def inspect(p, state, word):
    offset = KEY[p][state] ^ word
    return (offset & -offset).bit_length()-1 if offset else None


class Hit(NamedTuple):
    backend: str
    alert: int
    cursor: int
    paid: int
    guard: int
    tick: int
    position: int
    delay: int
    control: int
    old: int
    new: int

    @property
    def ray(self):
        return self.tick-908-self.position


def compact(j, c, *, backend="auto"):
    """Six-bit example. i=32-j/2, j even from 0 through 62, B=1602."""
    if j not in range(0, 63, 2):
        raise ValueError("expected even j from 0 to 62")
    return bank.launch(3, 3, 169-j, c, backend=backend)


def record(row, budget, *, top=230, backend="auto"):
    if top < 128:
        raise ValueError("need more cells on the west")
    qs = [(t, t-908-top, top-19) for t in range(budget+28+(top-123)//5)]
    engine, data = sample(row, qs, backend)
    packet = bank.head.packet(((q[1], w) for q, w in zip(qs, data)), -951)
    if packet is None or packet[0] > budget:
        raise ValueError("no alert in this recording")

    def read(t, z, width=1):
        a = z-qs[t][1]
        if not 0 <= a <= len(data[t])-width:
            raise ValueError("need more of the orbit")
        return int(data[t][a:a+width], 2)

    return engine, packet, read


def walk(engine, packet, read):
    """All displacements and tests after the first alert are bounded."""
    t, z, p, c, gates = packet
    x = z
    for d in range(21):
        x -= 2 if p and d < 7 else 3
    tick = t+21
    state = 0
    while True:
        i = inspect(p, state, read(tick, x-4, 5))
        if i is not None:
            break
        tick += 1
        x -= 4
        state = min(10, state+1)
    x -= i
    for d in range(6):
        value = read(tick+d, x+d-1, 3)
        if not value & 1:
            old, control = value >> 2, value >> 1 & 1
            new = read(tick+d+1, x+d)
            if new != old ^ control:
                raise AssertionError("wrong gated write")
            return Hit(engine, t, z, p, c, tick, x, d, control, old, new)
    raise AssertionError("enable absent")


def observe(row, budget, *, top=230, backend="auto"):
    return walk(*record(row, budget, top=top, backend=backend))


def verify(j, c, *, backend="auto"):
    hit = observe(compact(j, c, backend=backend), 26000, backend=backend)
    paid = int(j != 0)
    k = 32-j//2-paid
    r = 1664+2*k+paid
    rank = ((r-paid) & -(r-paid)).bit_length()-1
    q = bank.taps(rank+1)[rank]
    if (hit.paid, hit.guard, hit.ray) != (paid, c, q):
        raise AssertionError((j, c, hit, q))
    if (hit.ray >= bank.taps(8)[7]) != (k == 0):
        raise AssertionError("wrong width comparison")
    return hit


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="all compact even rear counts")
    args = parser.parse_args()
    values = range(0, 63, 2) if args.full else (0, 30, 46, 54, 58, 60, 62)
    ranks = set()
    for j in values:
        for c in range(2):
            hit = verify(j, c)
            ranks.add(hit.ray)
            if not c and j in (0, 30, 46, 54, 58, 60, 62):
                print(j, hit, hit.ray, flush=True)
    print(len(values)*2, "orbits, first differing rays", sorted(ranks))


if __name__ == "__main__":
    main()
