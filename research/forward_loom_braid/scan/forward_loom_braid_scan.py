"""Emit one Rule 110 row along a moving line of a Rule 30 orbit."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

COMMAND = {"scan": 7234849, "feed": 8124574, "count": 10231380, "half": 10180782}
TABLE = {"scan": (204, 170), "feed": (110, 170), "count": (52, 187), "half": (143, 68)}


def initial(a, b, c):
    return word(64*a+8*b+c, 7)


def board(bits, modes=None, *, target="", east="", right="0", backend="auto"):
    """Given n+3 bits, emit n values. target goes west of the final station."""
    n = len(binary(bits))-3
    modes = ("scan",)*n if modes is None else tuple(modes)
    if n < 0 or len(modes) != n or any(m not in COMMAND for m in modes):
        raise ValueError("supply three initial bits and one more bit per command")
    y = 0
    for m, s in zip(modes, bits[3:]):
        y = _evolve((y << 24) | (COMMAND[m] ^ int(s)), 15)
    tape = binary(target)
    if n:
        tape = preload(tape+word(y, 24*n), 15*n, (0,), backend)
    return Row(tape+initial(*map(int, bits[:3]))+binary(east), -len(tape), right=right)


def rule110(a, b, c):
    return (110 >> (4*a+2*b+c)) & 1


@dataclass(frozen=True)
class Trace:
    backend: str
    output: str
    stations: tuple[str, ...]


def replay(bits, modes=None, *, target="", east="", right="0", flip=None, backend="auto"):
    """Scan emits at +11, other commands report the high stored bit at +15.
    A diagnostic flip=(round, 'a'|'b'|'c') intervenes after sampling.
    """
    n = len(bits)-3
    modes = ("scan",)*n if modes is None else tuple(modes)
    row = board(bits, modes, target=target, east=east, right=right, backend=backend)
    edit = None
    if flip is not None:
        i, port = flip
        if i not in range(n) or port not in ("a", "b", "c"):
            raise ValueError("invalid flip location")
        dt, dx = {"a": (0, 6), "b": (0, 3), "c": (0, 0)}[port]
        edit = 15*i+dt, -9*i+dx
    windows = []
    for i in range(n):
        t, j = 15*i, -9*i
        windows.extend(((t, j-24, 31), (t+11, j-1, 1), (t+12, j-12, 6)))
    windows.append((15*n, -9*n-len(target), len(target)+7))
    name, samples = sample(row, windows, backend=backend, flip=edit)
    a, b, c = map(int, bits[:3])
    output, stations = [], []
    for i, m in enumerate(modes):
        s = int(bits[i+3])
        command, observed, guard = samples[3*i:3*i+3]
        if command != word(COMMAND[m] ^ s, 24)+initial(a, b, c):
            raise AssertionError(("entry", i))
        a ^= int(flip == (i, "a"))
        b ^= int(flip == (i, "b"))
        c ^= int(flip == (i, "c"))
        stations.append(f"{a}{b}{c}")
        if guard != word((54 if m == "half" else 59) ^ s, 6):
            raise AssertionError(("guard", i))
        if m == "scan" and int(observed) != rule110(a, b, c):
            raise AssertionError(("emission", i))
        k = 4*a+2*b+c
        a, b, c = TABLE[m][0] >> k & 1, TABLE[m][1] >> k & 1, s
        output.append(observed if m == "scan" else str(a))
    if samples[-1] != target+initial(a, b, c):
        raise AssertionError("final station or western continuation")
    stations.append(f"{a}{b}{c}")
    return Trace(name, "".join(output), tuple(stations))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1001110100110101")
    parser.add_argument("--modes", help="comma-separated scan, feed, count or half commands")
    args = parser.parse_args()
    print(replay(args.bits, args.modes.split(",") if args.modes else None))


if __name__ == "__main__":
    main()
