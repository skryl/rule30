"""Many independent tests in one 13-tick cyclic tag computation."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_grid_pace import compass_bell_crest_grid_pace as pace
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import PACKET, WALL


def tile(h, m, n):
    k = 2**h
    return (pace.C*3**h+pace.U*m+pace.D*n+pace.N*(k-n)+pace.V*n
            +pace.N*(k-m)+pace.W*m+pace.G*3**h+pace.P)


def seed(h, n, mask):
    if h < 0 or not 0 <= n < 2**h or len(binary(mask)) != 2**h-1:
        raise ValueError("invalid clock, threshold or mask")
    return "".join(tile(h, i if x == "1" else 2**h-1, n)*43
                   for i, x in enumerate(mask+"1"))


def port(h, i):
    return 12*(2**h*(pace.epoch(h)//36)+(1+3*2**h)*i)


def command(h, i):
    return 43*(2**h*(pace.epoch(h)-15)+36*(1+3*2**h)*i)+15


def read(w):
    binary(w)
    clocks = 0
    while 12*clocks < len(w) and w[12*clocks] == "1":
        clocks += 1
    h = 0
    while clocks > 1:
        h, clocks = h+1, clocks//3
    width = 36*(3**h+2*2**h+1)
    bound = w[3:width:6].count("1")
    left = [w[i+2:i+width:6].count("1") for i in range(0, 43*width*2**h, 43*width)]
    return h, bound, left


def encode(w):
    h, n, left = read(w)
    locations = {533*port(h, m)+61 for m in left}
    locations.add(533*port(h, n)+55)
    row = bytearray(WALL[::-1]*(port(h, 2**h-1)+1), "ascii")
    for i in locations:
        row[i-1] ^= 1
    return Row(row.decode("ascii"), 1, WALL, WALL[::-1])


@dataclass(frozen=True)
class Report:
    engine: str
    mark: int | None
    trace: int | None
    visits: int
    through: int


def replay(h, n, mask, *, backend="auto", extra=24):
    if extra < 0:
        raise ValueError("negative extra commands")
    w = seed(h, n, mask)
    row = encode(w)
    last = command(h, 2**h-1)+extra
    through = 13*last+11
    engine, trace = sample(row, ((t, 0, 3) for t in range(through+1)), backend)
    first = next((i for i, x in enumerate(trace) if x[:2] == "01"), None)
    visits = 0
    mark = None
    for j, (v, _) in enumerate(pace.heads(w, last+1)):
        if j % 36 != pace.MARK:
            continue
        visits += 1
        t = 13*j+10
        if trace[t] != "00"+v or trace[t+1][:2] != "0"+v:
            raise AssertionError((j, v, trace[t:t+2]))
        if v == "1":
            mark = j
            break
    index = next((i for i, x in enumerate(mask) if x == "1" and i < n), None)
    expected = None if index is None else command(h, index)
    if mark != expected or first != (None if expected is None else 13*expected+11):
        raise AssertionError((index, expected, mark, first))
    return Report(engine, mark, first, visits, through)


def noise(h=2, *, backend="auto"):
    """Check ordinary extra packets on one all-time negative bank."""
    if h < 2:
        raise ValueError("use at least two heights for nontrivial traffic")
    k = 2**h
    x = encode(seed(h, 0, "1"*(k-1)))
    last = 206+129*k
    windows = [(t, 0, 2) for t in range(last+1)]
    lanes = []
    for i in range(1, k-1):
        for d in range(k+1):
            site = 533*port(h, i)-41*d
            arrival = 206+129*d
            windows.extend((t, site, 2) for t in range(arrival))
            windows.append((arrival, site, 17))
            lanes.append((site, arrival))
    windows.sort()
    _, trace = sample(x, windows, backend)
    for (t, site, width), bits in zip(windows, trace, strict=True):
        if width == 2 and bits == "01":
            raise AssertionError(("early", t, site))
        if width == 17 and int(bits[::-1], 2) != PACKET << 1:
            raise AssertionError(("packet", t, site, bits))
    return len(lanes), last


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("mask")
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
