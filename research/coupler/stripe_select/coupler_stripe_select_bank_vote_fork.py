"""Follow a rewritten selector through a short gate into a near or far read."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG, check
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def initial(c, v, depth):
    if depth < 11 or depth % 2 != 1:
        raise ValueError("the optional far input is at an odd depth of at least 11")
    return Row(str(v)+"0"*(depth-8)+str(c)+"000000"+seed(1, 1, 1).data, -depth)


@dataclass(frozen=True)
class Decision:
    tick: int
    selector: int
    depth: int
    read: int
    written: int
    immediate: bool


def probe(row, visits, backend="auto"):
    """Sample the four launches and nearby rows on a single unedited trajectory."""
    width = 160
    horizon = 64
    windows = []
    for s in visits:
        for u in range(s-12288, s+1, 4096):
            windows.append((u-2048+15, u-2048+16, 1))
            windows.extend((u+t, u+t-width, width+32) for t in range(horizon+1))
    windows.sort()
    engine, frames = sample(row, windows, backend)
    data = dict(zip(windows, frames))

    def frame(s):
        return data[s, s-width, width+32]

    def triple(s):
        return tuple(map(int, frame(s)[width-7:width-4]))

    def scan(s):
        if frame(s)[width+3:] != TAG:
            raise AssertionError("missing launch")
        prior = data[s-2048+15, s-2048+16, 1]
        rays = [frame(s+t)[width-2*t-1:width-2*t+8] for t in range(horizon+1)]
        return check(s, prior, frame(s)[:width+2], rays)

    def decision(s):
        first, turn, relay = s-12288, s-8192, s-4096
        c = int(frame(first+7)[width-7])
        for u, a, b in ((first, 0, 1), (relay, 1, 0)):
            if frame(u)[width+3:] != TAG or frame(u)[width-3] != "1":
                raise AssertionError("missing short marker")
            if triple(u+7) != (c, a, b) or triple(u+9+2*b) != (c, a, b):
                raise AssertionError("short gate")
        v = scan(turn)
        if (v.depth, v.old, v.new) != (7, 1-c, c):
            raise AssertionError("selector was not flipped")
        if frame(turn+7)[width-7] != str(c) or frame(s)[width-7:width] != str(c)+"000000":
            raise AssertionError("misrouted selector")
        q = scan(s)
        if (q.depth == 9 and q.side == 1) != bool(c):
            raise AssertionError("wrong address")
        index = width-q.depth
        for t in range(q.delay+3+q.side, horizon):
            a, b, guard = map(int, frame(s+t)[index-1:index+2])
            if not guard:
                out, next_guard = map(int, frame(s+t+1)[index-1:index+1])
                if out != a ^ b:
                    raise AssertionError("missing CNOT")
                return Decision(s, c, q.depth, q.old, q.new, not next_guard)
        raise AssertionError("increase the finite test horizon")

    return engine, [decision(s) for s in visits]


def replay(rank=1, count=2, backend="auto"):
    if rank < 1 or count < 1:
        raise ValueError("supply a positive rank and visit count")
    visits = [(8192 << rank)*(4*n+1) for n in range(count)]
    engine, ordinary = probe(seed(1, 1, 1), visits, backend)
    depth = ordinary[0].depth
    rows = {(0, 0): ordinary}
    for c, v in ((0, 1), (1, 0), (1, 1)):
        _, rows[c, v] = probe(initial(c, v, depth), visits, backend)
    if rows[1, 0] != rows[1, 1] or any(z.depth != 9 for z in rows[1, 0]):
        raise AssertionError("distant bit affected the nearby operation")
    for x, y in zip(ordinary, rows[0, 1]):
        if (x.depth, y.depth) != (depth, depth) or x.read == y.read or x.written == y.written:
            raise AssertionError("far payload")
        if x.immediate == y.immediate:
            raise AssertionError("unchanged timing choice")
    return engine, rows


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=1)
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, rows = replay(args.rank, args.count, args.backend)
    for pins, events in rows.items():
        print(engine, pins, *events)


if __name__ == "__main__":
    main()
