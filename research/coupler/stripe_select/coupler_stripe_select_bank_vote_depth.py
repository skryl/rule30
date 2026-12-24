"""Trace self-timed reads, writes and returns at increasing depths."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row


TAG = f"{0x1BC5A7A7:029b}"[::-1]


@dataclass(frozen=True)
class Scan:
    start: int
    p: int
    delay: int
    side: int
    old: int
    raw: int
    new: int

    @property
    def depth(self):
        return 2*self.delay+1


def loaded(p, depth):
    row = seed(p, 1, 1)
    if not depth:
        return row
    return Row("1"+"0"*(depth-1)+row.data, -depth)


def check(start, previous, initial, frames):
    """Find the first pair fall before consulting the initial deep data."""
    def ray(t, j):
        return int(frames[t][1+j])

    k = next((v for v in range(1, len(frames)-4) if frames[v][1:3] != "11"), None)
    if k is None or k < 2:
        raise AssertionError(("increase the sample width", start))
    p = int(initial[-1])
    if str(p) != previous:
        raise AssertionError("the operand differs from the preceding output")
    if any(ray(t, 3) != p ^ (t % 2) for t in range(2, k+1)):
        raise AssertionError("lost operand")
    side = 1-ray(k, 1)
    depth = 2*k-side
    if initial[-2-depth] != "1" or "1" in initial[-1-depth:-2]:
        raise AssertionError("wrong marker position")
    old = int(initial[-2-(2*k+1)])
    if ray(k, -1) != old ^ (k % 2):
        raise AssertionError("wrong fetched bit")
    if side:
        other = int(initial[-2-2*k])
        toggle = (p ^ (k % 2)) & (1 ^ other ^ (k % 2))
        if ray(k+2, 3) != old ^ (k % 2) ^ toggle:
            raise AssertionError("wrong conditional update")
    raw = ray(k+3, 5)
    if raw != old ^ p ^ side:
        raise AssertionError("wrong write")
    if (k >= 5 or p or k == 2) and ray(k+3, 7) != side:
        raise AssertionError("wrong parity echo")
    new = ray(k+3+side, 5+2*side)
    if new != old ^ p:
        raise AssertionError("wrong corrected update")
    return Scan(start, p, k, side, old, raw, new)


def replay(p=1, count=10, backend="auto", *, depth=0, width=64):
    """Windows are finite test horizons. Lean proves the unbounded statement."""
    if count <= 0 or width < 8:
        raise ValueError("supply at least one positive start and eight western cells")
    row = loaded(p, depth)
    engine, times = rays(row, TAG, 4096*count, backend, site=3)
    if times != list(range(0, 4096*count+1, 4096)):
        raise AssertionError(("unexpected launch", times))
    windows = []
    span = (width-1)//2+5
    for s in times[1:]:
        windows.extend([(s-2048+15, s-2048+16, 1), (s, s-width, width+2)])
        windows.extend((s+t, s-t-1, 9) for t in range(span))
    windows.sort()
    _, observations = sample(row, windows, backend)
    data = dict(zip(windows, observations))
    results = []
    for s in times[1:]:
        previous = data[s-2048+15, s-2048+16, 1]
        initial = data[s, s-width, width+2]
        frames = [data[s+t, s-t-1, 9] for t in range(span)]
        rec = check(s, previous, initial, frames)
        if rec.p != p ^ ((s//4096) % 2):
            raise AssertionError("operand is out of phase")
        results.append(rec)
    return engine, results


def recurring(p=1, rank=0, visits=3, backend="auto"):
    if rank < 0 or visits < 2:
        raise ValueError("supply a nonnegative rank and at least two visits")
    first = 2 << rank
    count = first*(1+4*(visits-1))
    engine, scans = replay(p, count, backend)
    selected = scans[first-1::4*first]
    depth = selected[0].depth
    if len({(v.depth, v.side, v.p) for v in selected}) != 1:
        raise AssertionError("changed record")
    masks = {v.new ^ w.old for v, w in zip(selected, selected[1:])}
    if len(masks) != 1:
        raise AssertionError("unstable feedback polarity")
    _, loaded_scans = replay(p, count, backend, depth=depth)
    for v, w in zip(selected, loaded_scans[first-1::4*first]):
        if (v.depth, v.side, v.p) != (w.depth, w.side, w.p):
            raise AssertionError("the input changed its own address")
        if v.old == w.old or v.new == w.new:
            raise AssertionError("missing effect of the initial deep input")
    return engine, scans, selected, masks.pop()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=0)
    parser.add_argument("--visits", type=int, default=3)
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, scans, selected, mask = recurring(args.initial, args.rank, args.visits, args.backend)
    print(engine, "starts", len(scans), "slot", selected[0].depth, "polarity", mask)
    for v in selected:
        print(v)


if __name__ == "__main__":
    main()
