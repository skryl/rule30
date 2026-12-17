"""An independent third bit, a gate on a write and a zero branch."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.motor.loop import motor_loop as loop
from research.general.orbits import orbits
from research.quick_library.steer_word import quick_library_steer_word as motor
from research.quick_library.steer.quick_library_steer import bits, strip


BASE = 0x4BA2DA2A24


def encode(a, b, c, suffix=0):
    if any(v not in (0, 1) for v in (a, b, c)) or suffix < 0:
        raise ValueError("expected three bits and a natural suffix")
    return BASE | a | b << 1 | c << 28 | suffix << 84


@dataclass(frozen=True)
class Trace:
    runner: str
    inputs: str
    gate: int
    write: int
    target: int
    controls: str
    zero_result: int
    resets: tuple
    edit: tuple | None


def replay(a, b, c, suffix=0, *, edit=None, backend="auto"):
    """Read raw sites through the fourth attempt. Edits occur after sampling."""
    if edit not in (None, (22, 113), (45, 127)):
        raise ValueError("use an ordinary run or a single edit at 22 or 45")
    x = encode(a, b, c, suffix)
    row = motor.seed(loop.load(x))
    requests = [(0, 111, 29), (11, 108, 2), (22, 113, 23),
                (44, 116, 13), (45, 127, 1)]
    header = strip(-137, 137) + bits(motor.CRUISE, 30) + bits(loop.FRAME, 62)
    requests.extend((22*n, 19+2*n-137, len(header)) for n in range(1, 5))
    width = x.bit_length()
    for n in range(1, 4):
        requests.append((22*n, 111+2*n, width+20*n+8))
    requests.sort()
    runner, samples = orbits.sample(row, requests, backend, flip=edit)
    words = dict(zip(requests, samples))
    start, gate = words[0, 111, 29], words[11, 108, 2]
    first, second = words[22, 113, 23], words[44, 116, 13]
    out = int(words[45, 127, 1])
    resets = tuple(words[22*n, 19+2*n-137, len(header)] == header for n in range(1, 5))
    controls = second[0] + second[12]
    target, written = int(second[10]), int(first[0])
    assert start[0]+start[1]+start[28] == f"{a}{b}{c}"
    assert gate == str(1-(a & b))*2
    assert written == a & (1-b)
    assert first[2]+first[22] == f"{a}{c}"
    assert target == (c ^ written ^ (edit == (22, 113)))
    assert resets[:2] == (True, True)
    if edit != (22, 113):
        assert controls == f"{a}{1-b}"
        assert int(second[11]) == 1-(b | c)
        assert out == (c ^ (1-(a | b)))
        assert resets[2]
    if edit is None:
        assert resets[3] == bool(a | (1-b))
    if edit == (45, 127) and (a, b, c) == (0, 1, 1):
        assert resets[3]
    # In a special diagnostic, use the proved four-bit predecessor of the
    # edited row as an independent check on all the data at the third return.
    for n in range(1, 4):
        if n == 2 and edit == (22, 113):
            x ^= 1
        if n == 3 and edit == (45, 127):
            if (a, b, c) != (0, 1, 1):
                break
            x ^= 0xF00
        if not loop.enabled(x):
            break
        x = loop.payload(x)
        w = width+20*n+8
        assert words[22*n, 111+2*n, w] == bits(x, w)
    return Trace(runner, f"{a}{b}{c}", int(gate[0]), written, target,
                 controls, out, resets, edit)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--backend", default="auto")
    p.add_argument("--suffix", type=lambda v: int(v, 0), default=0)
    p.add_argument("--diagnostics", action="store_true")
    options = p.parse_args()
    for k in range(8):
        print(replay(k >> 2, k >> 1 & 1, k & 1, options.suffix, backend=options.backend))
    if options.diagnostics:
        for e in ((22, 113), (45, 127)):
            print(replay(0, 1, 1, options.suffix, edit=e, backend=options.backend))
