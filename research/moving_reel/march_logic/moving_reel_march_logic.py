"""Four unary changes on the travelling Rule 30 register."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# West trace, constrained east trace, and the 13-cell arm.
OPS = {
    "I": (0x3563e54, 0x800023, 0x87),
    "N": (0x3573e54, 0x800023, 0x87),
    "0": (0x3563e74, 0x898002, 0x86),
    "1": (0x3d63e54, 0x90123, 0x8f),
}


def apply(c, b):
    return {"I": b, "N": b ^ 1, "0": 0, "1": 1}[c]


def finite(w, width):
    """Compile from the last command towards the first, starting at a Flare wall."""
    data = bytearray(bit(251-i) for i in range(width))
    for c in reversed(w):
        a, b, arm = OPS[c]
        fresh = bytearray((arm >> i) & 1 for i in reversed(range(13)))
        for i in range(width-13):
            fresh.append(a & 1)
            a, b = (a | b) ^ (a >> 1) ^ (data[i] << 25), a
        data = fresh
    return data


def looping(w, width):
    """All cyclic shifts share one recursion. This never evaluates the register."""
    clocks = [OPS[c] for c in w]
    data = bytearray((clocks[0][2] >> i) & 1 for i in reversed(range(13)))
    for _ in range(width-13):
        data.append(clocks[0][0] & 1)
        clocks = [((a | b) ^ (a >> 1) ^ ((clocks[(i+1) % len(w)][2] >> 12) << 25),
                   a, ((h << 1) & 8191) | (a & 1))
                  for i, (a, b, h) in enumerate(clocks)]
    return data


def install(w, b, n, *, loop=False, full=False):
    if b not in (0, 1) or n < 0 or any(c not in OPS for c in w):
        raise ValueError("use I, N, 0, 1 and a binary input")
    if loop and (not w or full):
        raise ValueError("loop replay needs a nonempty program and a finite observation cone")
    if not loop and n != len(w):
        raise ValueError("finite replay takes the whole command list")
    width = max(64, 845*n) if full else 39*n+64
    data = (looping if loop else finite)(w, width)
    west = "".join(str(k) for k in data[::-1])
    left = "".join(str(bit(251-width-j)) for j in range(143))
    return Row(west+f"{82 | (b << 3):07b}"[::-1], -width, left, "0")


class Reading(NamedTuple):
    backend: str
    instructions: str
    history: str
    final_site: int


def replay(w, b=0, backend="auto", *, turns=None, full=False, edit=None):
    loop = turns is not None
    n = turns if loop else len(w)
    row = install(w, b, n, loop=loop, full=full)
    seq = "".join(w[i % len(w)] for i in range(n))
    if edit is not None and not 0 <= edit < n:
        raise ValueError("choose an instruction in the observed interval")
    windows = [(26*k, -13*k-48, 55) for k in range(n+1)]
    windows += [(26*k+t, -13*k-14, 1) for k in range(n) for t in range(26)]
    flip = None if edit is None else (26*edit, 3-13*edit)
    name, samples = sample(row, sorted(windows), backend, flip=flip)
    visits = [s for s in samples if len(s) == 55]
    controls = "".join(s for s in samples if len(s) == 1)
    assert controls == "".join(f"{OPS[c][0]:026b}"[::-1] for c in seq)
    history = []
    for k, cells in enumerate(visits):
        if k and not loop and n <= 64:
            assert cells[:48] == "".join(str(v) for v in finite(seq[k:], 48)[::-1])
        if k < n:
            assert int(cells[35:48][::-1], 2) == OPS[seq[k]][2]
        elif not loop:
            assert int(cells[35:48][::-1], 2) == 0x20f
        expected = (90 if k == 0 else 74) if b else 82
        assert int(cells[48:][::-1], 2) == expected
        history.append(cells[51])
        if k == edit:
            if b:
                raise ValueError("diagnostic raises a low input only")
            b = 1
        if k < n:
            b = apply(seq[k], b)
    return Reading(name, seq, "".join(history), 3-13*n)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="I copies, N inverts, 0 clears, 1 sets")
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--turns", type=int, help="repeat cyclically and sample this many turns")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    print(replay(args.program, args.bit, turns=args.turns, full=args.full, edit=args.edit))
