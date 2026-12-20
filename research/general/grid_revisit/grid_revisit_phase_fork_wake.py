"""A generated bit survives behind a common low pulse and restores the register."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_fork as fork
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import CODE, effective, pair, tick

# Phase-34 paths 42424444544 and 04014444 in eastern-to-western order.
PLATES = (
    0x14c826d4f5892ef950e88aa42fd1650e6b0dbc648f74fa4d04b6a29af3112ef1a4efd5da4a126989b7266ee625fb46ca50a330987f01f63573047a79fe914b14762f69cf5f921a77eb39768f8720a3d89cc0d97fce289f331c3f62aca83b4c86bcddd56f49ba1bce30289e1dca6c8ec7ed15758cb07b4cb8ecc9a98ed7b63838a7614ce0e931e2d6bd70bd8127f9171a701e565923bad06e60ca39ca93b78e64d08663c810fd72839c028649cf5d90b0409175435f31c3e32c446a26d88f89cf00dd9799d62dcc122baa682d0131c33cc2d98739408336939f3b722b440679300ca7d2dc7a7fdd479e4c6914812de9abb163f25fc0bb869d267045a194735079e0655e42c9fba3583cbfcbfdf1068bd1b74037114fe44a83b0c9c4fcaef7ca805bb19814d0fe922b2488372a81f08313a102e99679030670c85295344f32e1586c3c00b0ae05fadf07ffe1c45a1f37d12b3484248cbcc21ac095fc94471a5c3e9c87e8fca788baf96f9ce920f4740f0177a45358d048f245f7e86017403ef1225eb9843eeb335ca4bd9800630f377d8b6c2a74317d446245,
    0x5c3b47091d1a75fcf99a709cdae3a581f1807525b5dcf1d3e473bc9b93acbba690c4b39b6f95cdf97f4cadd63057db96dd2257cb3d08da4924bd188fe9441b9ece9a09504832330e86fcf0ac719e881a9123261db92e76a2e51de629321a7791886e26bb0dd640bfda7ff7147ab086716f2ce18bbce3e162e65f37bd75bc73dbc3a815dc0646dd66eb14c43ffe83b445aeea3424ef29fc0615d4656db26d1f9464052781b4813ddfddc5fd0c3b99a3f10be1b9cead989e70e3ef0b96fde4d3af9cffaf0ece54c3e80fedd3578c85cf905a0f71bb141e41ce5fe22d2c2306217dba9ab1fa3fd820,
)
WIDTH = 5111
PERIOD = 3845


@cache
def layers(stage):
    x = PLATES[stage]
    width, shift = ((3261, 10), (1850, 21))[stage]
    frames = []
    for p in range(34):
        assert effective(x) == pair(p+shift)
        frames.append(x)
        x = tick((pair(p) << width) + x) % (1 << width)
    assert x == frames[0]
    return tuple(frames)


@cache
def band(p):
    return f"{layers(0)[p % 34]:03261b}{layers(1)[(p+10) % 34]:01850b}"


@cache
def background():
    return "".join(band(24+31*n) for n in range(34))


def install(requests, data):
    source = fork.install(requests, data)
    return Row(source.data, 0, background(), source.right)


@dataclass(frozen=True)
class Pass:
    tick: int
    site: int
    common: int
    data: int
    restored: str


def replay(requests, data, *, count=5, flip=None, backend="auto"):
    """Sample the identical fronts, the next cells and the outgoing states.

    The windows for each return are fixed before any data are chosen.
    The receiver has two possible pulse times. Both are sampled, and
    the recovery state is identified from its observed pulse word.
    """
    if count < 1 or "1" not in requests:
        raise ValueError("positive count and at least one request required")
    if flip is not None and not 0 <= flip < count:
        raise ValueError("choose one of the sampled taps")
    row = install(requests, data)
    t = 14264+9180*requests.index("1")
    windows = []
    for n in range(count):
        j = -3261-WIDTH*n
        windows.extend(((t, t+j, 34), (t+1407, t+j-443, 20), (t+1419, t+j-431, 49)))
        t += PERIOD
    change = None
    if flip is not None:
        t, i, _ = windows[3*flip]
        change = (t, i+33)
    engine, cells = sample(row, windows, backend, flip=change)
    visits = []
    for n in range(count):
        t, i, _ = windows[3*n]
        raw, low, high = cells[3*n:3*n+3]
        if int(low[::-1], 2) == CODE["low"][1]:
            restored = "low"
        elif int(high[::-1], 2) == CODE["high"][1]:
            restored = "high"
        else:
            raise AssertionError("missing return pulse")
        visits.append(Pass(t, i+33, int(raw[:33][::-1], 2), int(raw[33]), restored))
    return engine, tuple(visits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests")
    parser.add_argument("data")
    parser.add_argument("--count", type=int, default=5)
    parser.add_argument("--flip", type=int, help="diagnostic flip after the selected sample")
    args = parser.parse_args()
    engine, visits = replay(args.requests, args.data, count=args.count, flip=args.flip)
    print(engine)
    for visit in visits:
        print(visit)
