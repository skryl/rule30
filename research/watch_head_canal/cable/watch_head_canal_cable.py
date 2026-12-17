"""Replay the period-28 Cable transmitter at small, literal scales.

The arbitrary upper row is packed low site first, starting at 1-2u.
For the full tag result the loaded clock supplies this row.  The demo
checks the local transmission mechanism, without a Loom receiver.
"""

from dataclasses import dataclass


# Values on the diagonals j-t, in the four consecutive temporal phases.
PHASE = (0xFC18B64, 0x0C5B27E, 0x2D93F06, 0xC9F8316)


def ambient(t: int, j: int) -> int:
    """The cold bit at tick t on site j-t."""
    return PHASE[t % 4] >> (j % 28) & 1


def tick(word: int) -> int:
    """An ordinary Rule 30 step with zero below the packed strip."""
    return (word << 1) ^ (word | (word >> 1))


def source(word: int) -> int:
    """One tick in the frame moving east at speed one."""
    return word ^ ((word >> 1) | (word >> 2))


@dataclass(frozen=True)
class Packet:
    low: int
    data: int
    pulse: int


def emit(word: int, u: int) -> Packet:
    """Compute a finite sender patch. No destination information is used."""
    if word < 0 or u <= 0 or u % 4:
        raise ValueError("Use a nonnegative word and a positive multiple of four.")
    upper = [word]
    for _ in range(u):
        upper.append(source(upper[-1]))
    # In the eastgoing frame index zero is site 1-2u+t. Negative
    # indices at tick u are to be cold, index zero itself stays live.
    width = 26*u+1
    z = sum(ambient(u, 1-k) << (width-k) for k in range(1, width+1))
    for east in reversed(upper[:-1]):
        prev = east
        for k in range(1, width+1):
            prev = (prev << 1) | (((z >> (width-k)) & 1) ^ bool(prev & 3))
        z = prev
    return Packet(-28*u, z, upper[-1] & 1)


def replay(word: int, u: int, until: int, flip=None) -> tuple[int, ...]:
    """Evolve the assembled packet on the actual lattice.

    Return discrepancies on 1-t at ticks u through until.  If specified,
    flip changes one site on that boundary at the given tick.
    """
    if until < u or (flip is not None and not u <= flip <= until):
        raise ValueError("Replay must include contact and any edit.")
    packet = emit(word, u)
    guard = 2*until+3
    base = packet.low-guard
    pad = sum(ambient(0, base+i) << i for i in range(guard))
    row = (packet.data << guard) | pad
    cold = sum(ambient(0, j) << (j-base) for j in range(base, 2))
    assert row >> (1-2*u-base) == word
    trace = []
    for t in range(until+1):
        port = 1-t-base
        if t == flip:
            row ^= 1 << port
        # Compare the entire certified western band, excluding any
        # artificial boundary at the far left of the simulated strip.
        end = port - 28*max(u-t, 0)
        assert not (((row ^ cold) >> t) & ((1 << (end-t))-1))
        if t >= u:
            bit = (row >> port & 1) ^ ambient(t, 1)
            assert bit == packet.pulse ^ (flip is not None and t >= flip)
            trace.append(bit)
        row, cold = tick(row), tick(cold)
    return tuple(trace)


if __name__ == "__main__":
    for seed in (0x583C, 0x583D):
        a = replay(seed, 12, 384)
        b = replay(seed, 12, 384, 211)
        print(f"{seed:#x}  contact {a[0]}  after 372 ticks {a[-1]}  edited {b[-1]}")
