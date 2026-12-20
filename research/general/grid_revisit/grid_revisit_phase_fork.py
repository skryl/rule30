"""Period-34 record lookup with independently moving query and payload states."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_phase import CODE, PHASE, effective, pair, tick

STATES = ("base", "low", "high")
# Eastern seed, width, phase shift, three (output, normalized delay) transitions.
TILES = {
    "up": (  # 44434431544
        0x53209b53d624bbe543a22a90bf459439ac36f1923dd3e93412da8a6bcc44bbc693bf27e71326c5e07327fa12f2318d04c308cc3ead8c0ed2d3412a090643e62ade9d62060b2dd7a3c08ed279e12e54dd35985643b831d9576e8c08c0e28da4cb2df64a5aefe5726835a721ff2be9d08eaf434938e219bf00f52764e7b0e2e97e70e48fb4b705c7ec0bf43c48c9876e4b9da8b947798a4c869de4621b89aec375902ff69ffdc51eac219c5bcb3862ef38f858b997cdef5d6f1cf6f0ea05770191b759bac5310fffa0ed116bba8d093bca7f018575195b6c9b47e5190149e06d204f77f7717f430e4d0d18722463b2c6e9434c861d9ad1cf0a7716025168d99992584189d08174cb3c81833864294a9a279970ac361e00585702fd6f83fff0e22d0f9be8959a4212465e610d604af966566f2a13226ba90cf11267fa2deb85504e482c2fff1e73c525f075418a06b37832377077530679fe914b14762f69cf5f921a77eb39768f05523129b0325eda8a5d8d6ef60578e5418c9f1a2e0115a38fdabedf0f90baa26cd07f0186232b97ee63b2cbda756238c2f50f99f822d5311e01e0106e2b616a458146edc0fbeb1265f9bc1e8841eb03226bb0dd640bfda7ff714,
        3587, 27, ((1, 2693), (1, 2693), (0, 2727)),
    ),
    "upPass": (  # 54444442104444
        0x29904da9eb125df2a1d115485fa2ca1cd61b796fc018cd5f2b384f589b0516f4dcb7646c662f643b831d9576e8c08c0e28da4ccafb30da8918420a6fef03a188b7388a617dea26514f86012e0046da2a672e6c879ccb621cd0ccd8ef074214521a712192b0d1182fa914e8a6ddb9000b125bb288ad59fc87b8182cd15af4927e9683daf837e30a5f0f110111b0165923bad06e60ca39ca93b78e64d08663c810fd72839c028649cf5d90b0409175435f31c3e32c446a26d88f89cf00dd9799d62dcc122baa682d0131c33cc2d98739408336939f3b722b440679300ca7d2dc7a7fdd479e4c6914812de9abb656a675b1decb342811a9f51761d9f57a4f3ad05a615b2ceeb082f190b9f20b41ee376283c839cbfc45a58460c42fb753563f47fb0416239b395e00003328bfb6dcee3765bb7b8ef629f580b0c869903a835a26f3b0a78039b6f0ee8b8768e123a34ebf9f334e139b5c74b03e300ea4b6bb9e3a7c8e779372759774d21896736df2b9bf2fe995bac60afb72dba448f8019bfc89edda54e07c88c2c675b4a17ff82f2c44a0c50359bc191bb83ba9833cff48a58a3b17b4e7afc90d3bf59cbb47c39051ec4e606cbfe7144f998e1fb156541da6435e6eeab7a4dd0de718144f0ee5364763f68abac6583da6,
        3758, 23, ((2, 2799), (1, 2833), (2, 2799)),
    ),
    "down": (  # 544431404444
        0x14c826d4f5892ef950e88aa42fd1650e6b0dbcb7e00c66af959c27ac4d828b7a6e5bb2363317b21dc18ecabb74604607146d26657d986d448c210537f781d0c45b9c4530bef51328a7c3009700236d1533973643ce65b10e68666c7783a10a290d3890c958688c17d48a74536edc8005892dd94456acfe43dc0c1668ad7a493f4b41ed7c1bf1852f87888088d80b2c9facad64fbf5a4f3517b2bbe592752d38cdc8d983ed96a7777fe6716f2ce18bbce3e162e65f37bd75bc778cd32991806668c3029062000c9bb2c87416fa75f39ff5e1d9ca987d079de9d0f59efbd457cb8ddfdc05b21466ac79fe333000d1ce36fe0c4ab16d854e862fa88c48aec5c7017dbcdb49b09738a07f95c814e7896864f8da26f3b0a78039b6f0ee8b8768e123a34ebf9f334e139b5c74b03e300ea4b6bb9e3a7c8e779372759774d21896736df2b9bf2fe995bac60afb72dba448f8019bfc89edda54e07c88c2c675b4a17ff82f2c44a0c50359bc191bb83ba9833cff48a58a3b17b4e7afc90d3bf59cbb47c39051ec4e606cbfe7144f998e1fb156541da6435e6eeab7a4dd0de718144f0ee5364763f68abac6583da6,
        3401, 23, ((2, 2561), (0, 2561), (2, 2561)),
    ),
    "downPass": (  # 2445144445244
        0xa641369360b413a5753d0044ace7c1bd5def9f7d7159f8178ad5d142a9bfc89edda54e07c88c2c675b4a17ff82f2c44a0c50359bc191bb83ba9833cff48a58a3b17b4e7afc90d3bf59cbb47c39051ec4e606cbfe7144f998e1fb156541da6435e6eeab7a4dd0de718144f0ee5364763f68abac6583da65c7664ec9cf61c5d2fce1c91f696e0b8fd817e87891930edc973b51728ef314990d3bc8c437135d86eb205fed3ffb8a5f82951e3afd80c17645ac1945588b9dc6dd0bb527cc5a3ef0aea24cf0ff5b2fc56fd94c94cf495e0442c793de9029ce6a2c1cb3e7913e9d1227639a4212465e610d604afe4a238d2e1f4e43f47e53c45d7cb7ce74907a3a0780bbd229ac68247922fbf4300ba01f78912f5cc21f7599ae525ecc0031879bbec5b6153a18bea23122bb171c05f6f36d26c25ce281fe5720539e25a193e3689bcec29e00e6dbc3bb4c826d4f5892ef950e88aa42fd1650e6b0dbcb7e00c66af959c27ac4d828b7a6e5bb2363317b21dc18ecabb74604607146d26596fb252d77f2b9341ad390ff95f4e84757a1a49c710cdf807a93b273d87174bf387247da5b82e3f605ee1791a2e0115a38fdabedf0f90baa26cd07f0186232b97ee63b2cbda756238c2f50f99f822d5311e01e0106e2b616a458146edc0fbeb1265f9bc1e8841eb03226bb0dd640bfda7ff714,
        3944, 27, ((1, 2965), (1, 2965), (2, 2965)),
    ),
    "adapter": (  # 244043000444
        0x53209b49b05a09d2ba9e80225673e0deaef7cfbeb8acfc0bc56ae8a154dfe44f6ed2a703e4461633ada50bffc179622506281acde0c8ddc1dd4c19e7fa452c51d8bda73d7e4869dface5da3e1c828f62730365ff38a27ccc70fd8ab2a0ed321af37755bd26e86f38c0a2787729b23b1fb455d632c1ed35d172e71658000c4209de7057f164d48a74536edc8005892dd94456acfe43dc0c1668ad7a493f4b41ed7c1bf1852f87888088d80b2c9facad64fbf5a4f3517b2bbe592752d38cdc8d983ed96a7777fe6716f2ce18bbce3e162e65f37bd75bc778cd32991806668c3029062000c9bb2c87416fa75f39ff5e1d9ca987d079de9d0f59efbd45791fbdaf7c6183491592441b49fad5cb9a4c017d3ad0fc9531b98d63f47fb0416239b395e00003329161848db4de78a685341b07c9257cc7ba3335c7db32d64bf81a6b868a2d8ae4eb87fad97e2b7eca64a67a4af022163c9ef4814e735160e59f3c89f4e8913b1cd2109232f3086b0257f2511c6970fa721fa3f29e22ebe5be73a483d1d03c05de914d634123c917df,
        3159, 20, ((1, 2394), (1, 2394), (2, 2394)),
    ),
    "rest": (  # 4
        0x29904da9eb125df2a1d115485fa2ca1cd61b78c91ee9f49a096d4535e6225d,
        246, 24, ((0, 180), (1, 180), (2, 180)),
    ),
}


@cache
def layers(tile):
    value, width, shift, _ = TILES[tile]
    frames = []
    for t in range(34):
        assert effective(value) == pair(t + shift)
        frames.append(value)
        value = tick((pair(t) << width) + value) % (1 << width)
    assert value == frames[0]
    return tuple(frames)


WIDTH = 12226
HEAD = 3159
PITCH = 9180


def query(k):
    return HEAD + WIDTH*(k+1) + 317


def data(k):
    return HEAD + WIDTH*k + 5605


@cache
def record(bit):
    phase = 4
    body = []
    first = ["up", "upPass"] if bit else ["down", "downPass"]
    for tile in first + ["adapter"] + ["rest"]*7:
        _, width, shift, _ = TILES[tile]
        body.append(f"{layers(tile)[phase % 34]:0{width}b}")
        phase += shift
    raw = "".join(body)[::-1]
    assert len(raw) == WIDTH and phase % 34 == 4
    return raw


def install(q, w):
    """Give every request its own active-low pin in the next record."""
    if len(binary(q)) != len(binary(w)):
        raise ValueError("one stored bit per request required")
    header = f"{layers('adapter')[4]:0{HEAD}b}"[::-1]
    cells = list(header + "".join(record(int(d)) for d in w+"0"))
    for k, bit in enumerate(q):
        if bit == "1":
            cells[query(k)] = "0"
    return Row("".join(cells), right=record(0))


@dataclass(frozen=True)
class Pulse:
    backend: str
    through: int
    tick: int | None
    state: str | None


def read(x, through, *, backend="auto"):
    """Observe the phase-24 border at ray 0. No address or payload argument."""
    windows = ((t, t, 2) for t in range(through+1))
    engine, pairs = sample(x, windows, backend)
    for t, cells in enumerate(pairs):
        if effective(int(cells[::-1], 2)) != pair(24+t):
            _, (word,) = sample(x, [(t, t, 49)], engine)
            for s, (n, code) in CODE.items():
                if (24+t) % 34 == PHASE[s] and int(word[:n][::-1], 2) == code:
                    return Pulse(engine, through, t, s)
            raise AssertionError(f"unexpected disturbance at {t}")
    return Pulse(engine, through, None, None)


def replay(q, w, *, backend="auto"):
    return read(install(q, w), 11838 + PITCH*max(0, len(w)-1), backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests", help="query bits, first record first")
    parser.add_argument("payload", help="logical payload bits")
    args = parser.parse_args()
    print(replay(args.requests, args.payload))
