"""A period-17 origin driving a period-34 tape on one Rule 30 orbit."""

from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import (
    CODE, SPAN, effective, instructions, layers, pair, tick,
)
from research.hidden_tile.follow.hidden_tile_follow_station import install as station


LINK = 0x178DCF15E373CE193FDF9E158E33D1623591ED11D9BC191BB83BA9833CFF48A58A3B17B4E7AFC90D3BF59CBB47C39051EC4E606CBFE7144F998E1FB156541DA6435E6EEAB7A4DD0DE718144F0EE5364763F68ABAC6583DA65C7664EC9CF61C5D2FCE1C91F696E0B8FD817B85E468B804568E3F6AFB7C3E42EA89B341FC06188CAE5FB98ECB2F69D588E30BD43E67E08B54C47807804


def install(a, b, c, f, u="", v=""):
    """The same bridge and F slot work with any continuation."""
    if f not in (0, 1):
        raise ValueError("F must be binary")
    pieces = [f"{LINK:01193b}"[::-1]+station(a, b, c).data]
    for i, bit in enumerate([1-f, f, 0, 0, *instructions(u, v)]):
        p = layers(bit)[(3+13*i)%34]
        pieces.append(f"{p:0{SPAN[bit]}b}"[::-1])
    return Row("".join(reversed(pieces)), -5442-5736*len(u))


def _packed(row, windows, flip):
    word = int(row.data[::-1], 2)
    now = 0
    for t, x, width in windows:
        while now < t:
            if flip and now == 155:
                word ^= 1 << (-row.start-now)
            word = tick(word)
            now += 1
        yield (word >> (x-t-row.start)) & ((1 << width)-1)


def replay(a, b, c, f, u="", v="", *, backend="auto", flip=False):
    """Scan the bridge, multiplier, and terminal clock without predicting arrival times."""
    row = install(a, b, c, f, u, v)
    probes = [(155, 0, 1), (375, 0, 1)]
    rays = [(-1737, 3, 1421, 49), (-5442, 55, 4247, 20)]
    if u:
        rays.append((row.start, 55+78*len(u), 4247+4342*len(u), 20))
    windows = sorted(probes+[(t, j+t, w) for j, _, end, w in rays for t in range(end+1)])
    if backend == "packed" or (backend == "auto" and not EXE.is_file()):
        name = "packed"
        words = _packed(row, windows, flip)
    else:
        name, bits = sample(row, windows, backend, flip=(155, 0) if flip else None)
        words = (int(s[::-1], 2) for s in bits)
    cells = dict(zip(windows, words, strict=True))
    reads = tuple(cells[key] for key in probes)
    arrivals = []
    for j, p, end, w in rays:
        for t in range(end+1):
            word = cells[t, j+t, w]
            if effective(word) != pair(p+t):
                matches = [s for s, (k, z) in CODE.items() if k <= w and word % (1 << k) == z]
                if len(matches) != 1:
                    raise AssertionError(f"unrecognized state at ray {j}, tick {t}")
                arrivals.append((j, t, matches[0]))
                break
        else:
            raise AssertionError(f"no change at ray {j}")
    return name, reads, arrivals


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "abcf":
        parser.add_argument(key, type=int, choices=(0, 1))
    for key in "uv":
        parser.add_argument(key, nargs="?", default="")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    engine, values, events = replay(args.a, args.b, args.c, args.f, args.u, args.v, flip=args.flip)
    print(engine, "diagnostic flip after tick 155" if args.flip else "ordinary orbit")
    for t, value in zip((155, 375), values):
        print(f"site 0 at tick {t} reads {value}")
    for ray, t, state in events:
        print(f"ray {ray} first breaks at tick {t}, site {ray+t}, state {state}")
