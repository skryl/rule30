"""A mixed live flag train, common source window and local collision.

The generation arithmetic is exact. Physical checks use short strips
with prescribed gaps, not the enormous actual Binary command dates.
"""
from research.general.orbits.orbits import sample
from research.queue_dial.collision.queue_dial_collision import FLAG, IDLE, PROGRAM
from research.queue_veto.cargo.queue_veto_cargo import respond
from research.queue_veto.delivery.queue_veto_delivery import Contact
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET


def stock(bits):
    if not bits or set(bits)-set("01"):
        raise ValueError("expected a nonempty binary label")
    return "".join("0100" if b == "1" else IDLE for b in bits)


def window(n, d=0):
    if n < 1 or d < 0:
        raise ValueError("invalid width or delay")
    width = 64 << d
    return ((1 << (2*n+14+d))-width, width)


def channel(bits, d=0):
    """Return both pop indices and the first whole run at that token."""
    stock(bits)
    a, size = window(len(bits), d)
    h = bits.count("1")
    z = bits.count("0")
    early = 4*a+1
    late = 4*(a+48)+2
    if h == 0:
        return early, late, IDLE, a//z-1, size
    r, offset = 0, len(bits)
    while offset+z+(h << r) <= a:
        offset += z+(h << r)
        r += 1
    for b in bits:
        count = 1 << r if b == "1" else 1
        if offset+count > a:
            if b != "1" or offset+count-a < size:
                raise AssertionError((bits, d, offset, count))
            return early, late, FLAG, r, offset+count-a
        offset += count
    raise AssertionError("lost token")


def source(bits, rounds=5):
    """Direct bitwise cyclic tag execution through complete passes."""
    word = stock(bits)
    h, z = bits.count("1"), bits.count("0")
    end = (rounds+1)*z+(h << rounds)
    r = 0
    for k, (phase, tape) in enumerate(PROGRAM.states(word, 4*end)):
        if phase != k % 4 or not tape or (not h and FLAG in tape):
            raise AssertionError("invalid live launch")
        if k == 4*((r+1)*z+(h << r)):
            expected = "".join(FLAG*(1 << r) if b == "1" else IDLE for b in bits)
            if tape != expected:
                raise AssertionError((k, tape, expected))
            r += 1
    if r != rounds+1:
        raise AssertionError("early stop")
    return k


def replay(gap, backend="auto"):
    """Isolated early gate and separate two-link terminal suffix."""
    if gap < 1:
        raise ValueError("gap must be positive")
    gate = Contact(0, 0, gap, 1, 1)
    row = Row(gate.strip(175), gate.mouth-175)
    x = gate.date+gate.mouth-31
    windows = [(gate.date+t, x, 17) for t in range(73)]
    for edit in (False, True):
        change = (gate.flight, gate.flight-gap) if edit else None
        mode, film = sample(row, windows, backend, flip=change)
        hits = [t for t, line in enumerate(film) if line.startswith("01")]
        if hits != ([72] if edit else []):
            raise AssertionError("unexpected local response")
        if edit and int(film[72][1:][::-1], 2) != PACKET:
            raise AssertionError("incorrect packet")
    return mode, tuple(respond("01"*180, 1-b, backend)[1:] for b in (0, 1))


if __name__ == "__main__":
    for label in ("00000", "00001", "10100", "11111"):
        print(label, source(label), channel(label))
    for g in (1, 2, 3, 17, 32):
        print(g, *replay(g))
