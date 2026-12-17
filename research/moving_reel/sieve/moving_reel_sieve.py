"""Replay the fixed-site Rule 30 substitution and both selection filters."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, pair_history
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


PULSES = (
    (0x7b4f69ff2627ff8ff69fda7b4, 0x2d65ac001990006008416b2d6),
    (0x7b4f69fff99ffff1feefda7b4, 0x2d65ac000440000c00016b2d6),
    (0x7b4f69ffffcf5bfff28fda7b4, 0x2d65ac00002020000c616b2d6),
    (0x7b4f69fff1fffed3feefda7b4, 0x2d65ac000c00010800016b2d6),
)
PROGRAM = "111110000"


def encode(register, *, full=False):
    """Install the original register, one pulse per bit, then the cold start."""
    n = len(binary(register))
    lo = -40-4576*(n+1) if full else -600-99*n
    wall = bytes(bit(246+j) for j in range(lo, 6))
    data = bytearray(wall)
    for lane in (register[::2], register[1::2]):
        for i in reversed(range(len(lane))):
            high = lane[i] == "1"
            a, c = PULSES[i % 4] if high else (0x7b4, 0x2d6)
            d = 99 if high else 11
            for j in reversed(range(len(data))):
                final = data[j]
                data[j] = a & 1
                a, c = (a | c) ^ ((a >> 1) | (final << (d-1))), a

    pair = tuple(x >> 314 for x in pair_history(457))
    inv = Inverse(143, *pair)
    old = bytes(data)
    for j in range(16-145, lo-1, -1):
        k = j+143
        data[j-lo] = inv.column(old[k-lo] if k <= 5 else 42 >> (k-6) & 1)
    data[16-144-lo] = pair[0] & 1
    data[16-143-lo] = pair[1] & 1
    for j in range(16-142, 6):
        data[j-lo] = wall[j-lo]
    left = "".join(str(bit(246+lo-j-1)) for j in range(143))
    right = "".join(str(bit(252+j)) for j in range(143))
    return Row(data.translate(bytes.maketrans(b"\x00\x01", b"01")).decode(), lo, left, right)


@dataclass(frozen=True)
class Result:
    backend: str
    output: str
    halved: str
    selected: str


def replay(register, backend="auto", *, full=False):
    row = encode(register, full=full)
    name, hit = first(row, "0011", 443+99*len(register), backend, site=-2)
    assert hit is None
    machine = track(PROGRAM)
    phase, y = machine.replay(1, register)
    windows = [(143+11*i+t, j, 1) for i in range(len(y))
               for t, j in ((5, -17), (7, -15), (9, -13))]
    obs = sample(row, windows, backend)[1] if windows else []
    one, two, three = ("".join(obs[i::3]) for i in range(3))
    assert one == y
    assert two == "".join(x if i % 2 == 0 else "0" for i, x in enumerate(y))
    assert three == "".join(x if i % 4 == 2 else "0" for i, x in enumerate(y))
    if len(register) % 4 == 3:
        assert phase == 0
        phase, half = machine.replay(phase, y)
        assert phase == 1 and half == two[::2]
        assert half[1::2] == three[2::4]
    return Result(name, one, two, three)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("register")
    parser.add_argument("--full", action="store_true", help="install the full proof bound")
    options = parser.parse_args()
    result = replay(options.register, full=options.full)
    print(result)
    print("next controls", result.selected[2::4])
