"""Finite replay of the two live accumulators and their historical gates."""
from __future__ import annotations

from research.bobbin.relay.bobbin_relay_rail import REGISTER, compile_prefix, sweep
from research.bobbin.relay.bobbin_relay_shadow import move

ENCODE = (1, 3, 4, 2)
Frame = tuple[int, int, int]
EXAMPLE = [(1, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1), (1, 0, 0)]


def program(frame: Frame) -> str:
    x, y, b = frame
    if set(frame) - {0, 1}:
        raise ValueError("frame must be binary")
    return f"0{x}11{y}{b}00000{b}11"


def ray(j: int, b: int) -> int:
    return 36*(14*j+6)+3+2*b


def extract(x: int, r: int) -> Frame:
    return (x >> r & 1, x >> (r+1) & 1, x >> (r+2) & 1)


def history(frames: list[Frame], initial=(0, 0), *, edit: tuple[int, int] | None = None):
    """Use scans up to the apex, then uninterrupted ordinary ticks.

    Optionally flip operand 0 or 1 only at the specified original write.
    """
    a, c = initial
    bits = "".join(program(f) for f in frames)
    width = 36*(1+len(bits))
    x = REGISTER[ENCODE[2*a+c]] | (compile_prefix(bits) << 36)
    written = []
    for j, (u, v, b) in enumerate(frames):
        a ^= u
        c ^= v
        for t in range(14):
            x, _ = sweep(x, width)
            if t != 5:
                continue
            r = ray(j, b)
            if edit is None or j <= edit[0]:
                assert extract(x, r) == (a, c, b)
            if edit is not None and j == edit[0]:
                x ^= 1 << (r+edit[1])
            written.append(extract(x, r))
    elapsed = 0
    events = []
    for k, j in enumerate(reversed(range(len(frames)))):
        t = 24+42*k
        x = move(x, t-elapsed)
        elapsed = t
        r = ray(j, frames[j][2])
        triple = extract(x, r)
        assert triple == written[j]
        fired = move(x, 1) >> (r+2) & 1
        assert fired == (triple[2] ^ (triple[0] | triple[1]))
        events.append((t, j, triple, fired))
    return events


def main():
    print("Compressed writes and ordinary forward ticks from the apex")
    for t, j, (x, y, b), out in history(EXAMPLE):
        print(f"+{t:3d}  frame {j}  {x} {'NOR' if b else 'OR '} {y} = {out}")
    print("Separate replay with first generated x inverted at its original write")
    print(history(EXAMPLE, edit=(0, 0))[-1])


if __name__ == "__main__":
    main()
