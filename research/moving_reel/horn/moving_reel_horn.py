"""One Track activation with a fixed-site alarm on the third output stream."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
from research.moving_reel.ballot.moving_reel_ballot import locked
from research.moving_reel.sieve.moving_reel_sieve import PROGRAM, PULSES
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def lane(w):
    return "".join(str(i % 4) if b == "1" else "." for i, b in enumerate(w))


def deck(u):
    """Install every enabled bank independently of the data values."""
    n = len(binary(u))
    blocks = []
    for i in range(max(1, n.bit_length())):
        if n >> i & 1:
            v = u[::2 << i]
            blocks.append(lane(v[1::2]) + "!" + "."*10 + lane(v[::2]))
        else:
            blocks.append(".")
    return "".join(blocks)


def encode(u, *, full=False):
    code = deck(u)
    n = len(u)
    bound = n + 12*max(1, n.bit_length())
    lo = -40-4576*bound if full else -600-143*len(code)
    data = bytearray(bit(246+j) for j in range(lo, 6))
    for letter in reversed(code):
        if letter == "!":
            pair, check = locked()
            inv = Inverse(143, *pair)
            old = bytes(data)
            for j in range(6-145, lo-1, -1):
                data[j-lo] = inv.column(old[j+143-lo])
            data[6-144-lo] = pair[0] & 1
            data[6-143-lo] = pair[1] & 1
            for j in range(6-142, 6):
                data[j-lo] = check[j]
        else:
            a, c = PULSES[int(letter)] if letter != "." else (0x7b4, 0x2d6)
            d = 99 if letter != "." else 11
            for j in reversed(range(len(data))):
                final = data[j]
                data[j] = a & 1
                a, c = (a | c) ^ ((a >> 1) | (final << (d-1))), a
    left = "".join(str(bit(246+lo-j-1)) for j in range(143))
    right = "".join(str(bit(252+j)) for j in range(143))
    return Row(data.translate(bytes.maketrans(b"\x00\x01", b"01")).decode(), lo, left, right)


def streams(row, backend, t, y):
    windows = [(t+11*i+d, j, 1) for i in range(len(y))
               for d, j in ((5, -17), (7, -15), (9, -13))]
    obs = sample(row, windows, backend)[1] if windows else []
    one, two, three = ("".join(obs[i::3]) for i in range(3))
    assert one == y
    assert two == "".join(x if i % 2 == 0 else "0" for i, x in enumerate(y))
    assert three == "".join(x if i % 4 == 2 else "0" for i, x in enumerate(y))
    return one, two, three


@dataclass(frozen=True)
class Result:
    backend: str
    first: int | None
    active: str
    output: str
    third: str
    edit: int | None


def replay(u, backend="auto", *, full=False):
    row = encode(u, full=full)
    horizon = 280+sum(11 if c == "." else 143 if c == "!" else 99 for c in deck(u))
    name, hit = first(row, "0011", horizon, backend, site=-2)
    if not u:
        assert hit is None
        return Result(name, hit, "", "", "", None)
    machine = track(PROGRAM)
    phase, v, start = 0, u, -11
    while not phase:
        phase, v = machine.replay(phase, v)
        start += 11
    phase, y = machine.replay(phase, v)
    one, two, three = streams(row, backend, start, y)
    end = start + 11*len(y)
    mark = sample(row, [(end, 9, 1)], backend)[1][0]
    assert mark == str(int("1" in three))
    if len(v) % 4 == 3:
        phase, half = machine.replay(phase, y)
        assert phase == 1 and half == two[::2] and half[1::2] == three[2::4]
    edit = None
    if mark == "0":
        assert hit == end+163
    else:
        assert hit is None
        streams(row, backend, end+253, v[::2].replace("1", PROGRAM))
        n = v[1::2].index("1")
        t = start+11*three.index("1")+9
        expected = t+(15, 80, 13, 30)[n % 4]
        edit = first(row, "0011", expected+1, backend, site=-2, flip=(t, -13))[1]
        assert edit == expected
    return Result(name, hit, v, one, three, edit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("register")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(args.register, full=args.full))
