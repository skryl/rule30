"""One literal input cell and a diagnostic at a later real Queue tap."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, lay, verify_safe

PLANS = {
    "prior": (Program(("0", "10")), 514, 103, 0x641, 0x646, 0, 88, 29),
    "child": (Program(("1", "00")), 98, 25, 0x201, 0x206, 5, 23, 3),
}


def previous_byte(x, y):
    for i in range(7, -1, -1):
        x = x << 1 | (y >> i & 1) ^ bool(x & 3)
    return x & 255


PRED = [[previous_byte(x, y) for y in range(256)] for x in range(4)]


def undo(y, count):
    """Inverse on the moving finite word with zero right tail."""
    length = (y.bit_length()+7)//8
    v = y.to_bytes(length, "big")
    for _ in range(count):
        x = 0
        r = bytearray(length)
        for i, t in enumerate(v):
            x = r[i] = PRED[x & 3][t]
        v = r
    return int.from_bytes(v, "big")


@lru_cache(None)
def patch(mode):
    """Single constant patch. No dependence on the input bit."""
    _, t, k, tail, _, _, _, _ = PLANS[mode]
    width = k*41
    lower = sum((COLUMNS[i % 533] >> 8 & 1) << (width-i-1) for i in range(width))
    target = lower | (0xbce4fc8 | tail << 30) << width
    return undo(target, t) >> t


def install(mode, n, b):
    _, t, k, _, _, offset, _, _ = PLANS[mode]
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return lay(n, patch(mode) ^ ((1-b) << (41*k+30-t+offset)))


@dataclass(frozen=True)
class Direct:
    mode: str
    word: str
    edit: bool
    tap: tuple[int, int, int]
    first: int | None
    lock: tuple[int, int] | None


def replay(mode, n, b, edit=False, backend="auto"):
    x = install(mode, n, b)
    p, t, k, _, seed, offset, j, lock = PLANS[mode]
    w = ("1" if mode == "prior" else "")+str(b)
    tape = list(p.states(w, 2))
    if (mode == "prior" or b) and 2*(launch(3, tape[1][1])-launch(0, w)) != t:
        raise AssertionError("wrong live instant")
    top = int(x.data[41*k+30-t:][::-1], 2)
    if (evolve(seed, 2*launch(0, w)) != top or evolve(top, 32) != top ^ 1 or
            evolve(top, 1) >> 9 != int("".join(p.rules)[::-1], 2)):
        raise AssertionError("wrong tap, age or table")
    pin = 41*(n+k)+31
    initial = pin-t+offset
    deadline = t+55+129*(n+k)
    if b and n <= (198 if mode == "prior" else 10):
        if not t < deadline < 2*(launch(6, tape[2][1])-launch(0, w)):
            raise AssertionError("alarm outside marked interval")
    windows = {(i, 0, 2) for i in range(deadline+1)}
    windows.update(((0, initial, 1), (t, pin, 1)))
    if b and not edit:
        windows.add((t+55, pin-31, 17))
        locked = None
    else:
        locked = (t+44, pin-30) if b else (t+lock, 41*(n+j)+1)
        windows.add((*locked, 11))
    windows = sorted(windows)
    name, values = sample(x, windows, backend, flip=(t, pin) if edit else None)
    data = dict(zip(windows, values, strict=True))
    if int(data[0, initial, 1]) != b ^ (mode == "child"):
        raise AssertionError("wrong initial singleton")
    bit = int(data[t, pin, 1])
    if bit != (b or mode == "child"):
        raise AssertionError("incorrect later tap")
    if locked:
        if int(data[(*locked, 11)][::-1], 2) not in SAFE:
            raise AssertionError("missing lock")
    elif int(data[t+55, pin-31, 17][::-1], 2) != 2*PACKET:
        raise AssertionError("missing first packet")
    start = next((i for i in range(deadline+1) if data[i, 0, 2] == "01"), None)
    if start != (deadline if b and not edit else None):
        raise AssertionError("alarm disagreement")
    return name, Direct(mode, w, edit, (t, pin, bit), start, locked)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=0)
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    verify_safe()
    for mode in PLANS:
        for b in (0, 1):
            print(*replay(mode, args.n, b))
            if args.diagnostic:
                print(*replay(mode, args.n, b, True))
