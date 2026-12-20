"""An exact delay counter with a generated, non-consuming zero flag."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_fork as fork
from research.general.grid_revisit import grid_revisit_phase_fork_xor as xor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, pair, tick

# Both plates preserve the register. Plate zero charges on one, plate one always.
PLATES = (
    0x53209b49b05a09d2ba9e80225673e0deaef7cfbeb8acfc0bc56ae8a154dfe44f6ed2a703e4461633ada50bffc179622506281acde0c8ddc1dd4c19e7fa452c51d8bda73d7e4869dface5da3e1c828f62730365ff38a27ccc70fd8ab2a0ed321af37755bd26e86f38c0a2787729b23b1fb455d632c1ed32e3b32764e7b0e2e97e70e48fb4b705c7ec0bdc2f2345c022b471fb57dbe1f217544d9a0fe030c46572fdcc76597b4eac47185ea1f33f045aa623c03c020dc56c2d48b028ddb81f7d624cbf3783d1083e86662f6d4dd8e46a459895f876cb4219a2b7f7190149e06d204f77f7717f430ee668fc42f86e73ab66279c38fbc2e5bf7934ebe73febc3b39530fa03fb74d74db96c0dc5c0adb0b899477cf178a51881c65125e153cf70d57cc7ba3335c7db32d64bf81a6b868a2d8ae4eb87fad97e2b7eca64a675abb095b7b8487cf91840635aa3371809d243245b1925a67e96ae501c3bae679d28d2f3086b0257f2511c6970fa721fa3f29e22ebe5be73a483d1d03c05de914d634123c917dfa1805d00fbc4897ae610fbaccd7292f660018c3cddf62db0a9d0c5f5118915d8b8e02fb79b693612e7140ff2b9029cf12d0c9f1b44de7614f00736de1dd,  # 2444454200444
    0x53209b53d624bbe543a22a90bf459439ac36f1923dd3e93412da8a6bcc44bbc693bf57692849a626dc99bb9897ed1b29428cc261fc07d8d5cc11e9e7fa452c51d8bda73d7e4869dface5da3e1c828f62730365ff38a27ccc70fd8ab2a0ed321af37755bd26e86f38c0a2787729b23b1fb455d632c1ed32e3b32764e7b0e2e97e70e48fb4b705c7ec0bdc2f2345c022b471fb57dbe1f217544d9a0fe030c46572fdcc76597b4eac47185ea1f33f045aa623c03c020dc56c2d48b028ddb81f7d624cbf3783d1083d60644d761bac817fb4ffee28f5610ce2de59c31779c7c2c5ccbe6f7aeb78ef19a6532300ccd1860520c40019376590e82df4ebe73febc3b39530fa03fb74d5e32173e41683dc6ec507907397f88b4b08c1885f6ea6ac7e8ff6082c473672bc000066522c3091b69bcf14d0a68360a27f3d84d75d751b27455c2df22fcb2d82b75bf689b1a62d46c2317328615ebf71b2374c08b234ad9668fd1c0d16844607e970fa721fa3f29e22ebe5be73a483d1d03c05de914d634123c917dfa1805d00fbc4897ae610fbaccd7292f660018c3cddf62db0a9d0c5f5118915d8b8e02fb79b693612e7140ff2b9029cf12d0c9f1b44de7614f00736de1dd,  # 4244445400244
)


@cache
def layers(b):
    x = PLATES[b]
    frames = []
    for p in range(34):
        assert effective(x) == pair(p)
        frames.append(x)
        x = tick((pair(p) << 3579) + x) % (1 << 3579)
    assert x == frames[0]
    return tuple(frames)
WIDTH = 30691
PERIOD = 22950


def _sample(p):
    return f"{phase.layers(1)[p % 34]:01194b}"


def _tiles(p, tiles):
    body = []
    for tile in tiles:
        _, width, shift, _ = fork.TILES[tile]
        body.append(f"{fork.layers(tile)[p % 34]:0{width}b}")
        p += shift
    return "".join(body)


@cache
def band(cmd):
    """East-to-west cells of one instruction. The zero operand comes first."""
    z, b = map(int, binary(cmd))
    record = ["down", "downPass"] if z else ["up", "upPass"]
    cells = (_sample(24) + f"{layers(b)[37 % 34]:03579b}" + _tiles(37, ["rest"]*3)
             + _sample(109) + f"{xor.layers(1)[122 % 34]:03579b}" + _tiles(122, ["rest"]*3)
             + _sample(194) + _tiles(207, record+["adapter"]+["rest"]*7)
             + _sample(207) + f"{xor.layers(0)[220 % 34]:03579b}" + _tiles(220, ["rest"]*6))
    assert len(cells) == WIDTH and int(cells[18832]) == z and int(cells[4057]) == b
    return cells


def install(requests, program=(), tail="00"):
    """Query k starts the count at 270*k. No query leaves every port idle."""
    requests = binary(requests)
    if not requests:
        raise ValueError("include at least the request for slot zero")
    source = fork.install(requests, "1"+"0"*(len(requests)-1))
    prefix = "".join(band(cmd) for cmd in program)
    return Row(prefix[::-1]+source.data, -len(prefix), band(tail), source.right)


@dataclass(frozen=True)
class Visit:
    nominal: int
    positive: int
    pulse: int
    state: str
    tap: int
    zero: int
    pins: str


def replay(k, program=(), *, tail="00", count=None, flip=None, backend="auto"):
    """Observe actual pulse words, raw nominal cells and the generated selectors.

    The arithmetic predicts the windows for the diagnostic. A flip changes
    just one selector after its sample. In that case the returned flag can
    cease to agree with the count, and later windows follow the altered flag.
    """
    if count is None:
        count = len(program)+1
    if k < 0 or count < 1 or (flip is not None and not 0 <= flip < count-1):
        raise ValueError("choose a nonnegative query and record a visit after any flip")
    row = install("0"*k+"1", program, tail)
    c, d = 270*k, int(k == 0)
    windows, visits = [], []
    change = None
    for n in range(count):
        j = -WIDTH*n
        t = 11826 + PERIOD*n
        a = t + 34*c
        pulse = a + 12*(1-d)
        tap = a + 500
        pins = str(row[j-18833])+str(row[j-4058])
        windows.extend([(t, j+t, 1), (pulse, j+pulse, 49), (tap, j+tap-675, 1)])
        visits.append((t, pulse, tap, pins))
        if n == flip:
            change = windows[-1][:2]
            d ^= 1
        c += int(pins[1-d])
        d &= 1-int(pins[0])
    engine, cells = sample(row, sorted(windows), backend, flip=change)
    values = dict(zip(sorted(windows), cells, strict=True))
    result = []
    for n, (t, pulse, tap, pins) in enumerate(visits):
        raw, word, selector = (values[w] for w in windows[3*n:3*n+3])
        state, = [s for s, (w, v) in phase.CODE.items()
                  if int(word[:w][::-1], 2) == v]
        result.append(Visit(t, int(raw), pulse, state, tap, int(selector), pins))
    return engine, tuple(result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("query", type=int, help="start with 270 times this index")
    parser.add_argument("program", nargs="*", help="instructions as two bits, zero arm first")
    parser.add_argument("--tail", default="00", help="repeated instruction, default hold")
    parser.add_argument("--count", type=int, help="include this many visited ports")
    parser.add_argument("--flip", type=int, help="diagnostic flip after observing this selector")
    args = parser.parse_args()
    engine, visits = replay(args.query, args.program, tail=args.tail,
                             count=args.count, flip=args.flip)
    print(engine)
    for visit in visits:
        print(visit)
