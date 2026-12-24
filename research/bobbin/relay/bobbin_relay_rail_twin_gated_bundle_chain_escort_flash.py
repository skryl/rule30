"""Bit-serial instructions at moving collisions on Rule 30.

A finite-state reader follows each branch without a stationary command
tap. A straight external line is still required for the return. The raw
test uses a small uncompressed bank. The longer arithmetic route tests
supply synthetic pairs and measure only the reader.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_trigger import (
    View, address, data, film, plus, width,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_launch import jump
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

GATE = View(31665, 46413)


def word(card):
    if not 0 <= card < 2**53:
        raise ValueError("card exceeds 53 bits")
    return [int(card == 0)]+[(card >> k) & 1 for k in range(53)]


def decode(d, code):
    if code < 15 or code%15:
        raise ValueError("invalid address")
    v, r = divmod(code//15-1, d)
    b, a = divmod(v, 64*d)
    if not 2*d <= a < b < 64*d:
        raise ValueError("out of range or too slow")
    return r, a, b


def wall(frames, debit=0):
    return View(370290*frames+15*debit, 543348*frames)


def site(p):
    # A pair read in increasing physical site order, far then near.
    return p.time, 407+p.time-p.rays, 2


def reader(d, read):
    """Yield each contact with its decoded word and optional relaunch.
    No initial command and no source state are passed to the reader.
    """
    if d < 1 or width(d) > 2**53:
        raise ValueError("unsupported dimension")
    charge = 54*d
    beta = charge+54
    units = beta+charge
    p = GATE
    step = wall(54, charge)
    line = wall(1, -1)
    leave = jump(plus(GATE, wall(53)), wall(charge, -units))
    while True:
        sense = read(site(p))
        if sense == "11":
            p = plus(p, step)
            continue
        if sense == "10":
            yield p, 0, None
            return
        if sense != "01":
            raise ValueError("bad stop pair")
        hit = p
        code = 0
        for k in range(53):
            p = plus(p, wall(1))
            bit = read(site(p))
            if bit not in ("01", "10"):
                raise ValueError("bad command pair")
            code |= int(bit[0]) << k
        r, a, b = decode(d, code)
        p = plus(p, leave)
        while p.time*line.rays != p.rays*line.time:
            p = plus(p, wall(charge, -units))
        yield hit, code, p
        step = wall(beta*a-units*d, units*d)
        p = plus(p, plus(wall(beta*b-units*r, units*r), GATE))


def check(d, i, commands):
    """Independent absolute-coordinate specification for prescribed commands."""
    if i <= 0:
        raise ValueError("expected positive input")
    c = 54*d
    beta, units = c+54, 2*c+54
    reads, events = {}, []

    def sensor(frames, spent, pair):
        time = 15*(24686*frames+spent)+31665
        reads[time, 407+time-543348*frames-46413, 2] = pair

    for j in range(i):
        sensor(54*j, c*j, "11")
    j = i
    for turn, command in enumerate(commands):
        f = beta*j-c*i
        h = plus(wall(f, c*i), GATE)
        if command is None:
            events.append((h, 0, None))
            sensor(f, c*i, "10")
            break
        a, b = command
        q, r = divmod(j, d)
        card = address(d, r, a, b)
        for k, bit in enumerate(word(card)):
            sensor(f+k, c*i, "10" if bit else "01")
        origin = units*j-c*i
        events.append((h, card, wall(origin, -origin)))
        if turn+1 == len(commands):
            break
        for k in range(q):
            frames = origin+beta*(b+a*k)-units*(r+d*k)
            sensor(frames, c*i-units*(j-r-d*k), "11")
        j = a*q+b

    observations = reader(d, reads.pop)
    for result in events:
        if next(observations) != result:
            raise RuntimeError("incorrect contact, card or relaunch")
    if reads:
        raise RuntimeError("unconsumed samples")
    return events


def replay(backend="auto"):
    """One native row loaded with the first four bits of both second
    commands of the four-label example. The short bank tests the raw
    physical collision only, independently of the large reader schedule.
    """
    bits = word(207420690)[:4]+word(67491390)[:4]
    front = 4
    row = Row(data(front), 408, film(3, bits))
    cells = []
    for k in range(len(bits)):
        for n in range(front+1):
            cells.append(site(plus(wall(k, n), GATE)))
    name, actual = sample(row, cells, backend)
    expected = ["11" if n < front else ("10" if b else "01")
                for b in bits for n in range(front+1)]
    if actual != expected:
        raise RuntimeError("native guard mismatch")
    return name, cells[-1][0], len(cells), [v[::-1] for v in actual[front::front+1]]


if __name__ == "__main__":
    print(replay())
