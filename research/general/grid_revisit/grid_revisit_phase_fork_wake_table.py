"""Address a programmable four-entry table with a live Rule 30 count."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_fork_wake as wake
from research.general.grid_revisit import grid_revisit_phase_fork_xor as xor
from research.general.grid_revisit.grid_revisit_phase_fork_counter import _sample, _tiles
from research.general.grid_revisit.grid_revisit_phase_fork_wake_half import epoch
from research.general.lamp_stop.octave_half import cycle
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, pair

WIDTH = 272
SEED = 0x486137B8ADB6DA57463FC17A79FB73C502FC5DDBCA9158C06066CBD1F2AFA7B794FA
# Index by the four-bit truth table, least significant entry first.
TABLE = (
    0x2CADB6BC, 0x2CAD46AF, 0x2CAD41A8, 0x2CAD46AA,
    0x2CAD454C, 0x2CAD4E5A, 0x2CAD41AD, 0x2CAD46A0,
    0x2CAD43F8, 0x2CAD43FC, 0x2CAD4F19, 0x2CAD43F7,
    0x2CAD4548, 0x2CAD4543, 0x2CAD41A6, 0x2CAD4E59,
)


def receiver():
    return cycle(SEED, WIDTH, [pair(18+i) for i in range(34)], 68)


def selector(mask):
    if mask not in range(16):
        raise ValueError("table must fit in four bits")
    return cycle(TABLE[mask], 32, receiver()[1], 272)[0]


def code(odd, d):
    return 0x281C0 if odd else 0xD480 + (int(d) << 19)


def point(n):
    return -3533-5511*n


def install(requests, data, operands, mask):
    """Only the program length and the table select the receiver setting."""
    row = xor.install(requests, data, operands)
    n = len(operands)
    return connect(row, 24+85*n, epoch(n), mask)


def connect(row, phase, t, mask):
    """Install the receiver immediately west of a pulse source."""
    words = receiver()[0]
    gate = selector(mask)
    a = wake.layers(0)[phase % 34]
    strip = f"{a:03261b}{words[-t % 68]:0272b}{gate[-t % 272]:032b}"
    return Row(strip[::-1]+row.data, row.start-3565, right=row.right)


def _job(p, b):
    order = ["up", "upPass"] if b else ["down", "downPass"]
    return _sample(p)+_tiles(p+13, order+["adapter"]+["rest"]*7)


def ternary(a, b, c, mask, *, k=0):
    """Use one independent record per bit, including an enable loaded last.

    The first bit takes two samples. The XOR of the first two bits takes
    four. Reset and load separate this computed address from the enable.
    k selects a multiple of four request positions to preserve the address.
    """
    if k < 0 or any(v not in (0, 1) for v in (a, b, c)):
        raise ValueError("nonnegative index and three bits required")
    p = 24+85*5
    prefix = _job(p, False)+_job(p+13, c)
    row = xor.install("0"*(4*k)+"1", "0"*(4*k)+str(int(a)), f"0{int(b)}000")
    chain = Row(prefix[::-1]+row.data, row.start-len(prefix), right=row.right)
    return connect(chain, p+26, epoch(5)+20136, mask)


@dataclass(frozen=True)
class Contact:
    wake_time: int
    wake_site: int
    head: int
    data: int
    departure: int
    word: int
    inlet: int
    tick: int
    site: int
    result: int


def replay(requests, data, operands, mask, *, flip=False, audit=False, backend="auto"):
    """Observe the actual data cell, departure and gate on a single light cone.

    flip=True changes one wake bit at run time. With audit=True, also check
    the period-68 idle prefix and all 32 selector cells up to contact.
    """
    if "1" not in requests:
        raise ValueError("at least one request required")
    row = install(requests, data, operands, mask)
    n = len(operands)
    k = requests.index("1")
    d, delay = int(data[k]), 270*k
    for bit in operands:
        delay += 1-d
        d ^= int(bit)
    return observe(row, epoch(n), delay, mask, flip=flip, audit=audit, backend=backend)


def observe(row, nominal, delay, mask, *, flip=False, audit=False, backend="auto"):
    when = nominal+34*delay
    end = nominal+229+68*(delay//2)
    j = row.start+32
    i = j+WIDTH+when
    windows = [(when, i, 34), (end, j+end, 20),
               (end, j+end-32, 32), (end+42, j+end+10, 1)]
    if audit:
        windows.extend((t, j+t-32, 34) for t in range(end))
    engine, values = sample(row, sorted(windows), backend, flip=(when, i+33) if flip else None)
    observed = dict(zip(sorted(windows), values, strict=True))
    raw, front, inlet, result = (observed[w] for w in windows[:4])
    if audit:
        clock = receiver()[1]
        gate = selector(mask)
        for t, site, width in windows[4:]:
            word = observed[t, site, width]
            if effective(int(word[32:][::-1], 2)) != clock[(t-nominal) % 68]:
                raise AssertionError(f"premature departure at {t}")
            if int(word[:32][::-1], 2) != gate[(t-nominal) % 272]:
                raise AssertionError(f"incorrect selector at {t}")
        if effective(int(front[:2][::-1], 2)) == clock[(end-nominal) % 68]:
            raise AssertionError("output clock did not break")
    return engine, Contact(when, i+33, int(raw[:33][::-1], 2), int(raw[33]), end,
                           int(front[::-1], 2), int(inlet[::-1], 2), end+42, j+end+10, int(result))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests")
    parser.add_argument("data")
    parser.add_argument("operands")
    parser.add_argument("mask", type=lambda x: int(x, 0))
    parser.add_argument("--flip", action="store_true", help="change the one wake cell")
    parser.add_argument("--audit", action="store_true", help="check all earlier ticks")
    args = parser.parse_args()
    print(*replay(args.requests, args.data, args.operands, args.mask, flip=args.flip, audit=args.audit))
