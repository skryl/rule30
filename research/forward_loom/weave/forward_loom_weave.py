"""Replay a period-34 weighted pulse by direct ordinary Rule 30 evolution."""

from argparse import ArgumentParser
from functools import lru_cache

PAIR = 0x98333983958D9B333
PAD = (240 << 948) | 0xc94471a5c3e9c87e8fca788baf96f9ce920f4740f0177a45358d048f245f7e86017403ef1225eb9843eeb335ca4bd9800630f377d8b6c2a74317d446245762e3831b8bdc19c3781a5499e2dc4700f43c751685726e7f1e8fbb8048e9f239de4dc9d65dd3486259cdb7cae6fcbfa656eb182bedcb6e912
BLOCK = {
    "M": (1401, 27, 0x1c41a2f46dd00dc453f912a0ec32713f2bbdf23e160ca2ac45cee36e85da93e62d1f78575126787fad97e2b7eca64a675abb095b7b8487cf91840635aa3371809d243244bbe3d2b8a6ff107ac96ed5f302d9ec9d4ca435fe88b85fac7c95b750eddf15b268d3a71d800c8e68f93b560a7054123c917dfa1805d3d223466ceceaf49e9494e00869fa343cd242f32d4339dbc14bf77a09d94adface71ba02184b2dd91cddbb3042b7bdb70cb03e300ea4),
    "N": (1242, 32, 0x388345e8dba01b88a7f22541d864e27e577be47c2c1945588b9dc6dd0bb527cc5a3ef0aea24cf0ff5b2fc56fd94c94ceb57612b6f7090f9f23080c6b5466e3013a48648977c7a5714dfe20f592ddabe605b3d93a99486bfd1170bf58f92b6ea1dbbe21abf20544bfb3faede91fba23b7c096a7bd9b5d9ec818213551d8e8b8e02fb79b693612e7140ff2b9029cf12d0c9f1b44de7614f00736de1dd),
    "E": (1293, 22, 0x1c41a2f46dd00dc453f912a0ec32713f2bbdf23e160ca2ac45cee36e85da93e62d1f78575126787fad97e2b7eca64a67a4af021c7c7810f6e08b414daf1c3e0458c79cbd667a00eba3c58587681f839bdfa6c309df80b3e1f5ad58f659d7642a4d6125e5d63eb1f8be43b6a406c2dd102838d3dcbbfab5d7e8401dd4ec2b88750de5034e1223a9eb125df2a1d115485fa2ca1cd61b78c91ee9f49a096d4535e6225d),
}
COMMAND = {"0": "MNN", "1": "NMN", "-": "N"}


def pair(t):
    return (PAIR >> (2 * (t % 34))) & 3


def step(x):
    """One ordinary tick in coordinates r = site - time."""
    return x ^ ((x >> 1) | (x >> 2))


@lru_cache(maxsize=None)
def field(block, phase):
    width, _, x = BLOCK[block]
    mask = (1 << width) - 1
    for t in range(phase % 34):
        x = step(x | (pair(t) << width)) & mask
    return x


def install(word, bit, high=0):
    """Bit zero of the integer is the last ray reached by the pulse."""
    if bit not in (0, 1) or high < 0 or set(word) - set(COMMAND):
        raise ValueError("expected 0, 1 or - and a nonnegative upper word")
    blocks = "".join(COMMAND[a] for a in word) + "E"
    x = PAD | (bit << 957) | (high << 958)
    width, phase = 0, 17
    for b in blocks:
        n, delta, _ = BLOCK[b]
        x = (x << n) | field(b, phase)
        width += n
        phase = (phase + delta) % 34
    return x, width, phase


def history(word, bit):
    ray = sum(1242 if a == "-" else 3885 for a in word) + 1293
    tick = 699 + 26 * bit
    yield tick, ray, bit
    for a in word:
        if a == "-":
            tick += 928 if bit else 980
            bit ^= 1
            ray -= 1242
        else:
            tick += 2969 + 34 * (int(a) == bit)
            ray -= 3885
        yield tick, ray, bit


def replay(word, bit, high=0):
    x, width, phase = install(word, bit, high)
    verify = list(history(word, bit))
    t, _, final = verify[-1]
    end = t + (972 if final else 998)
    clock = 1697 + sum(954 if a == "-" else 2969 for a in word)
    samples = {t: (ray, b) for t, ray, b in verify}
    for t in range(end):
        if (x & 3) != pair(phase + t):
            raise AssertionError(f"early crossing at {t}")
        if t in samples:
            ray, b = samples[t]
            if ((x >> (ray + 1)) & 1) != 1 - b:
                raise AssertionError(f"wrong intermediate bit at {t}")
        x = step(x)
    if (x & 1) or not pair(phase + end) & 1:
        raise AssertionError("missing leading edge")
    return width + 957, end, (end - clock) // 34


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="0 and 1 test the stored bit, - toggles it")
    parser.add_argument("bit", type=int, choices=(0, 1))
    args = parser.parse_args()
    pin, t, score = replay(args.word, args.bit)
    print(f"input site {pin}, first leading edge {t}, score {score}")
