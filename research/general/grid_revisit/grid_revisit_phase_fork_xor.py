"""A retained query bit controls subsequent armed reads and accumulated delay."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_fork as fork
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, pair, tick

# Plate zero holds, plate one inverts. Both increase delay on an armed input.
PLATES = (
    0x53209b49b05a09d2ba9e80225673e0deaef7cfbeb8acfc0bc56ae8a154dfe44f6ed2a703e4461633ada50bffc179622506281acde0c8ddc1dd4c19e7fa452c51d8bda73d7e4869dface5da3e1c828f62730365ff38a27ccc70fd8ab2a0ed321af37755bd26e86f38c0a2787729b23b1fb455d632c1ed32e3b32764e7b0e2e97e70e48fb4b705c7ec0bdc2f2345c022b471fb57dbe1f2175449e95dca4d213ceb361d570ad899270a85f8e52c65d9a4f3914ce30d7cc70f8cb111a89b623e273c03765e6758b73048aea9a0b404c70cf30b661ce5020cda4e7cedc8ad1019e4c0326f2edc38114ed398dd3ae65836c3e3996e0f8838cc0a687f491592441b49fad5cb9a4c017d3ad0fc9531b98d63f47fb040b2c0c581086fdf0a3b3908a7751efe13b002d64744136499ae596c15badfb23a0e5130f1291f1c4b4fecd3acfe2b7eca64a67a4af022163c9ef4814e735160e59f3c89f4e8913b1cd2109232f3086b0257f2511c6970fa721fa3f29e22ebe5be73a483d1d03c05de914d634123c917dfa1805d00fbc4897ae610fbaccd7292f660018c3cddf62db0a9d0c5f5118915d8b8e02fb79b693612e7140ff2b9029cf12d0c9f1b44de7614f00736de1dd,  # 2444250404444
    0x53209b53d624bbe543a22a90bf459439ac36f1923dd3e93412da8a6bcc44bbc693bf27e71326c5e07327fa12f2318d04c308cc3ead8c0ed2d3412a090643e62adfc5e88f7ebe78e53a64aa3349bdff335981a7bcd789d7e39f6ee6b2a0ed321af37755bd26e86f38c0a2787729b23b1fb455d632c1ed32e3b32764e7b0e2e97e70e48fb4b705c7ec0bdc2f2345c022b471fb57dbe1f217544d9a0fe030c46572fdcc76597b4eac47185ea1f33f045aa623c03c027ea00788c61eb44c7bfdb48d3c254324e7aec8582048baa1af98e1f1962235136c47c4e7806ecbcceb16e60915d534168098e19e616c6c11528b9f9eb30361011d827a31953e9403b243d3c73fcb50c3b99a3f10be1b9cead989e70e3ef0b9691a8808c193e6d754d1c06bbb002b4e6a4062df536499ae596c15badfb23a0e5130f1291f1c4b4fecd3acfe2b7eca64a67a4af022163c9ef4814e735160e59f3c89f4e8913b1cd2109232f3086b0257f2511c6970fa721fa3f29e22ebe5be73a483d1d03c05de914d634123c917dfa1805d00fbc4897ae610fbaccd7292f660018c3cddf62db0a9d0c5f5118915d8b8e02fb79b693612e7140ff2b9029cf12d0c9f1b44de7614f00736de1dd,  # 4424404304444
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


WIDTH = 5511


@cache
def band(parity, bit):
    """One section in east-to-west order, already in its initial clock phase."""
    p = (24 + 85*parity) % 34
    body = f"{phase.layers(1)[p]:01194b}"
    p = (p + 13) % 34
    body += f"{layers(bit)[p]:03579b}"
    for _ in range(3):
        body += f"{fork.layers('rest')[p]:0246b}"
        p = (p + 24) % 34
    assert len(body) == WIDTH
    return body


def operand(n):
    return -3544-WIDTH*n


def install(q, w, stream=""):
    """Only the indicated finite XOR operands change the zero background."""
    source = fork.install(q, w)
    prefix = "".join(band(n % 2, int(b)) for n, b in enumerate(binary(stream)))
    left = "".join(band(n % 2, 0) for n in (len(stream), len(stream)+1))
    return Row(prefix[::-1]+source.data, -len(prefix), left, source.right)


@dataclass(frozen=True)
class Pass:
    tick: int
    site: int
    cell: int
    armed: int
    operand: int


def replay(q, w, stream="", *, count=5, flip=None, backend="auto"):
    """Check live taps and later raw arm cells on a single orbit.

    The recurrence predicts sample windows for this diagnostic. A flip, when
    supplied, changes one tap after sampling it. All later sample positions
    use the perturbed recurrence. No flips are made in an ordinary replay.
    """
    if count < 1 or "1" not in q:
        raise ValueError("positive pass count and at least one request required")
    if flip is not None and not 0 <= flip < count:
        raise ValueError("choose a tap among the recorded passes")
    row = install(q, w, stream)
    k = q.index("1")
    d = int(w[k])
    t = 12326 + 9180*k
    windows = []
    for n in range(count):
        site = t-675-WIDTH*n
        windows.extend(((t, site, 1), (t+383, site-136, 1)))
        d ^= n == flip
        t += 4097 + 34*(1-d)
        d ^= row[operand(n)]
    change = None if flip is None else windows[2*flip][:2]
    engine, values = sample(row, windows, backend, flip=change)
    visits = tuple(Pass(*windows[2*n][:2], int(values[2*n]), int(values[2*n+1]),
                        row[operand(n)]) for n in range(count))
    return engine, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests")
    parser.add_argument("payload")
    parser.add_argument("operands", nargs="?", default="")
    parser.add_argument("--count", type=int, default=5)
    parser.add_argument("--flip", type=int, help="diagnostic flip after observing this tap")
    args = parser.parse_args()
    backend, visits = replay(args.requests, args.payload, args.operands,
                             count=args.count, flip=args.flip)
    print(backend)
    for visit in visits:
        print(visit)
