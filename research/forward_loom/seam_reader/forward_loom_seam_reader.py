"""Passive readout of complete Seam queues from single ordinary rows.

The initial row and one-site alarm are those of forward_loom_seam.
No result of this decoder is fed back to Rule 30.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.seam.forward_loom_seam import TABLE, packed, step


class Data(NamedTuple):
    phase: int
    tape: str
    history: str
    unread: str
    live: bool


class Point(NamedTuple):
    tick: int
    age: int
    data: Data


def ray(x, dt):
    """Site dt after dt ticks depends only on x at sites 0 and above."""
    for _ in range(dt):
        x ^= (x >> 1) | (x >> 2)
    return x & 1


def feed(x, script):
    """Advance the reference east word from site 1 with site 0 supplied."""
    for c in script:
        x = step(x) ^ int(c)
    return x


def saved(right, t):
    """Scan at most two measured cells per frame, from east to west."""
    history = ""
    reference = 106
    for j in range(t//20):
        location = t - (20*j+4)
        x = feed(reference, "0111")
        b = ((right >> location) & 1) ^ ray(2*x, location)
        if b:
            # A real true frame has another high at offset 6. A new
            # terminal clock agrees at 4 but differs at 6.
            test = ray(2*feed(x, "11")+1, location-2)
            if ((right >> (location-2)) & 1) != test:
                break
        history += str(b)
        reference = feed(x, str(b)+"111"+"0111"*3)
    return history


def scan_west(z, bound):
    """Spatial sites 0,-1,... have increasing significance in z."""
    def pull(x, n):
        for _ in range(n):
            x = (x >> 1) ^ (x | (x << 1))
        return x

    pending = ""
    for _ in range(bound+2):
        if not pull(z, 6) & 1:
            if not pending:
                return "", True
            if pending[-1] != "1":
                raise ValueError("missing terminal frame")
            return pending[:-1], False
        pending += str(pull(z, 4) & 1)
        z = pull(z, 20)
    raise ValueError("western bound too small")


def decode(row, bound):
    """Observe sites -20*bound-26 through 20*bound+7 at a frame or cycle."""
    origin = 20*bound+26
    right = row >> origin
    t = right.bit_length()-8
    if not 0 <= t <= 20*bound:
        raise ValueError("missing eastern endpoint")
    west = int(format(row & ((1 << (origin+1))-1), f"0{origin+1}b")[::-1], 2)
    unread, live = scan_west(west, bound)
    history = saved(right, t)
    copies = "0001"*history.count("1")
    if live:
        return Data(0, copies, history, unread, live)
    phase = 2*(1-((right >> 2) & 1))
    train = "".join("0100" if b == "1" else "00" for b in unread) + "01"
    return Data(phase, train+copies, history, unread, live)


def schedule(bits, cycles):
    """Execute the actual tag table, saving all reached command boundaries."""
    tape = "".join(b+"010" for b in bits) + "1000"
    age = 0

    def take():
        nonlocal tape, age
        out = TABLE[age % 4] if tape[0] == "1" else ""
        tape = tape[1:] + out
        age += 1
        return out

    issued = []
    for _ in range(len(bits)+1):
        issued.append("".join(take() for _ in range(4)))
    expected = {}
    for j, packet in enumerate(issued):
        expected[20*j] = age, tape
        for _ in packet:
            if take() == "11":
                return expected
    for j in range(cycles+1):
        expected[20*len(issued)+10*j] = age, tape
        for _ in range(4):
            take()
    return expected


def replay(bits, cycles=4, edit=None):
    if cycles < 0:
        raise ValueError("negative cycle count")
    before = schedule(bits, cycles)
    if edit is not None:
        if not 0 <= edit < len(bits) or 20*edit not in before:
            raise ValueError("unreached or fixed frame")
        new = bits[:edit] + str(1-int(bits[edit])) + bits[edit+1:]
        after = schedule(new, cycles)
        change = 20*edit+5
    else:
        after = before
        change = -1

    stop = max(after)
    bound = len(bits)+1+(cycles+1)//2
    origin = 20*bound+26
    upper = 20*bound+7
    mask = (1 << (origin+upper+1))-1
    x = packed(bits, -origin-stop, upper+stop)
    frames = []
    for t in range(stop+1):
        if t == change:
            x ^= 1 << (origin+stop+1)
        check = before if t < change else after
        if t in check:
            age, tape = check[t]
            data = decode((x >> stop) & mask, bound)
            assert (data.phase, data.tape) == (age % 4, tape)
            frames.append(Point(t, age, data))
        x = step(x)
    return frames


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits")
    p.add_argument("--edit", type=int)
    p.add_argument("--cycles", type=int, default=4)
    args = p.parse_args()
    for a in replay(args.bits, args.cycles, args.edit):
        print(a)


if __name__ == "__main__":
    main()
