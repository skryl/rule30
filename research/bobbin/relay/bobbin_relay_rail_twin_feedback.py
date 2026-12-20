"""A physical AND feeding the repeating two-stage zero test.

The ordinary runner checks tick one and the front marker. Moving rear
samples use simultaneous inverse scans, whose physical dates grow
exponentially. A diagnostic overwrites one contact on a separate copy.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail import fill
from research.bobbin.relay.bobbin_relay_rail_count import load
from research.bobbin.relay.bobbin_relay_rail_fifteen import cross, masks
from research.bobbin.relay.bobbin_relay_rail_growth import MARK, PULSE, sweep
from research.bobbin.relay.bobbin_relay_rail_twin_stage import (
    BEFORE, END, LEAD, _decode, _prepare, program, trits,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def span(k: int, j: int) -> int:
    return 46 + 2932*k + 1254 + 3493*j


def debit(k: int, j: int) -> int:
    return 22*k + 10 + 30*j


def port(k: int, j: int, r: int) -> int:
    """r starts at one, immediately after the AND plus the first record."""
    return 2 + span(k, j)*r


def spent(k: int, j: int, r: int) -> int:
    """Inverse passes from the tick-one row before the r-th zero contact."""
    return (15*debit(k, j)-12)*r-1


@dataclass(frozen=True)
class Return:
    ray: int
    count: int
    contact: int


@lru_cache(maxsize=16)
def _material(a: int, k: int, j: int, rounds: int) -> tuple[int, int]:
    """A finite prefix of the common stock, independent of both operands."""
    raw, width = program(k, j)
    word, n = 1, 1  # the next plate starts with one
    for r in reversed(range(rounds)):
        tail = load(PULSE*debit(k, j), word) & ((1 << n)-1)
        word = _prepare(BEFORE, raw | (tail << width), width+n)
        n += width
        if r == 0:
            return _prepare("2", word, n), n
        strip = (0x44895DCDF6 ^ (a << 23)) | (word << 44)
        n += 46
        word = (1 | (fill(strip, 2) << 2)) & ((1 << n)-1)
    raise ValueError("expected at least one round")


def initial(a: int, p: int, q: int, k: int, j: int, rounds: int) -> Row:
    """Truncate the row just past the last measured moving ray."""
    if any(bit not in (0, 1) for bit in (a, p, q)):
        raise ValueError("expected bit controls")
    stock, n = _material(a, k, j, rounds)
    head = 0xFBB7701C60DC | (a*0x3001000) | (1-p) | ((1-q) << 1)
    return Row(f"{head | (stock << 48):0{n+48}b}", 1-(n+48))


def start(row: Row, backend="auto") -> tuple[str, int]:
    width = len(row.data)
    engine, (frame,) = sample(row, [(1, 2-width, width)], backend)
    return engine, int(frame, 2)


def endpoints(frame: int, k: int, j: int, backend="auto") -> tuple[int, int]:
    """Read both complete markers, given an actual or diagnostic tick-one row."""
    n = port(k, j, 1)
    row = Row(f"{frame & ((1 << n)-1):0{n}b}", 1-n)
    windows = [(13, 14-n, n)]
    windows.extend((t, t+1-n, 2) for t in range(13, 13+15*(132*k+57+160*j)+9))
    _, raw = sample(row, windows, backend)
    data = int(raw[0], 2)
    if data >> 48 != program(k, j)[0]:
        raise ValueError("wrong program at tick 14")
    forward = "".join("2" if s[0] == "1" else s[1] for s in raw[1:])
    backward = trits(data, n, 15*(debit(k, j)+k) + len(END))
    return _decode(forward, PULSE[::-1], LEAD)[0], _decode(backward, PULSE, (END,))[0]


def returns(frame: int, k: int, j: int, rounds: int,
            force: tuple[int, int] | None = None) -> list[Return]:
    """Read successive counts and contacts, with an optional single override.

    A forced contact at round r toggles the suffix of one inverse bit column.
    At that column, consecutive bits differ by the incoming carry. Replacing
    one bit therefore complements every later one if its value changes.
    """
    if rounds < 1 or min(k, j) < 0:
        raise ValueError("invalid repetition count")
    if force is not None:
        index, bit = force
        if not 0 <= index <= rounds or bit not in (0, 1):
            raise ValueError("invalid contact")
        if index == 0:
            frame = (frame & ~4) | (bit << 2)
    depth = spent(k, j, rounds) + 15*k + len(MARK)
    opened, hot = 0, 0
    pulse = masks(PULSE*(k+1))
    marker = masks(MARK)
    offset = 0
    result = []
    for r in range(1, rounds+1):
        n = port(k, j, r)
        d = spent(k, j, r)
        opened, hot = sweep((opened, hot), frame >> offset, n-offset, depth)
        planes = (opened >> d, hot >> d)
        diff = (planes[0] ^ pulse[0]) | (planes[1] ^ pulse[1])
        pos = (diff & -diff).bit_length()-1
        if pos < 0 or pos > 15*k or pos % 15 or tuple(
            (z >> pos) & ((1 << len(MARK))-1) for z in planes
        ) != marker:
            raise ValueError(f"missing marker at round {r}")
        count = pos // 15
        _, emitted = cross(opened, hot, (frame >> n) & 1, depth)
        contact = (emitted >> d) & 1
        if force is not None and index == r and contact != bit:
            contact = bit
            # Keep the old carry at d so other cells at the intervention
            # date stay unchanged. Only deeper inverse layers can react.
            emitted ^= (1 << depth) - (1 << (d+1))
        result.append(Return(n, count, contact))
        opened, hot = hot | emitted, emitted
        offset = n+1
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-k", type=int, default=1)
    parser.add_argument("-j", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    params = args.k, args.j, args.rounds
    print("p q | AND | front rear | successive count/contact pairs | runner")
    for p in range(2):
        for q in range(2):
            row = initial(0, p, q, *params)
            engine, frame = start(row)
            f, r = endpoints(frame, args.k, args.j)
            chain = " ".join(f"{z.count}/{z.contact}" for z in returns(frame, *params))
            print(f"{p} {q} |  {(frame >> 2) & 1}  | {f:5} {r:4} | {chain:<30} | {engine}")


if __name__ == "__main__":
    main()
