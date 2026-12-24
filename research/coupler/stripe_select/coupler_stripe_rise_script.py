"""Replay finite command lists by comparing physical pairs on one orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_rise_offset import BASE, PERIOD, require_runner
from research.coupler.stripe_select.coupler_stripe_rise_pair import verdict
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG, check
from research.general.orbits.orbits import suffix
from research.general.rule30.rule30 import Row

WIDTH = 160
STEPS = 64


def phase(word):
    if any(c not in "01" for c in word):
        raise ValueError("expected a binary word")
    return 40+sum(3 << (3*j) for j, bit in enumerate(word) if bit == "1")


def window(t):
    return t, t-WIDTH, WIDTH+32


def compile_row(word, backend, cut=None, trim=False):
    # This exact prefix suffices for every requested sample in the replay.
    _, (bits,) = suffix(BASE, [window(phase(word)*PERIOD)], backend)
    if cut is not None:
        if not 15 <= cut <= WIDTH:
            raise ValueError("cut must lie within the editable sample")
        j = WIDTH-cut
        bits = ("0"*j if trim else bits[:j])+str(1-int(bits[j]))+bits[j+1:]
    elif trim:
        raise ValueError("trimming requires a cut")
    return Row(bits, -WIDTH)


def ranks(n, backend):
    _, rows = suffix(BASE, [window(PERIOD << j) for j in range(n)], backend)
    return [WIDTH-bits[:WIDTH].rindex("1") for bits in rows]


def boundary(depths, m):
    for h in (m, m+1):
        if depths[h]+1 < depths[h+1]:
            return h, depths[h]+1
    raise AssertionError("two consecutive single-cell steps")


@dataclass(frozen=True)
class Scan:
    clock: int
    marker: int
    data: int
    reply: int
    following: int
    handoff_tick: int


@dataclass(frozen=True)
class Round:
    first: Scan
    second: Scan
    result: str
    tick: int


def measure(table, local, clock):
    def frame(dt):
        return table[window(local+dt)]

    if frame(0)[WIDTH+3:] != TAG:
        raise AssertionError("missing physical stamp")
    pairs = [frame(k)[WIDTH-2*k-1:WIDTH-2*k+8] for k in range(STEPS+1)]
    prior = table[local-2048+15, local-2048+16, 1]
    g = check(clock*PERIOD, prior, frame(0)[:WIDTH+2], pairs)
    if g.p != 1 or g.delay < 8:
        raise AssertionError("not a far scan")
    i = WIDTH-(2*g.delay+1)
    begin = g.delay+3+g.side
    old, source = map(int, frame(begin)[i-1:i+1])
    if g.new != source:
        raise AssertionError("wrong source")
    for t in range(begin, begin+5):
        if frame(t)[i+1] == "0":
            answer = int(frame(t+1)[i-1])
            if answer != old ^ source:
                raise AssertionError("wrong XOR")
            scan = Scan(clock, 2*g.delay-g.side, 2*g.delay+1, source, answer,
                        clock*PERIOD+t+1)
            return scan, [p[1:3] for p in pairs]
    raise AssertionError("first XOR did not arrive")


def observe(row, count, backend):
    """The verdict alone selects the next launch. count bounds this replay only."""
    origin, s, step = 0, 1, 1
    trace = []
    for _ in range(count):
        t = s+19*step
        u, v = (s-origin)*PERIOD, (t-origin)*PERIOD
        windows = []
        for start in (u, v):
            windows.append((start-2048+15, start-2048+16, 1))
            windows.extend(window(start+k) for k in range(STEPS+1))
        engine, fields = suffix(row, windows, backend)
        table = dict(zip(windows, fields))
        first, first_pairs = measure(table, u, s)
        second, second_pairs = measure(table, v, t)
        k = next(j for j, bits in enumerate(first_pairs) if bits != "11")
        side = first_pairs[k][1] == "0"
        on = all(bits == "11" for bits in second_pairs[:k])
        result = verdict(on, second_pairs[k], side)
        if s*PERIOD+3*k >= t*PERIOD:
            raise AssertionError("overlapping probes")
        expected = ("tie" if first.marker == second.marker else
                    "first" if first.marker > second.marker else "second")
        if expected != result:
            raise AssertionError("wrong comparison")
        if first.handoff_tick >= t*PERIOD or second.handoff_tick >= (t+19*step)*PERIOD:
            raise AssertionError("late XOR")
        # Check the one-tick write on the immediate neighbor of the shallower marker.
        i = WIDTH-min(first.marker, second.marker)
        for start in (u, v):
            before, after = table[window(start)], table[window(start+1)]
            if int(after[i-1]) != int(before[i-1]) ^ int(before[i]):
                raise AssertionError("marker failed to control the physical write")
        trace.append(Round(first, second, result, t*PERIOD+3*k))
        if result == "tie":
            break
        # Rebase the exact sampled tail. Nothing to its west can affect it.
        origin, row = t, Row(table[window(v)], -WIDTH)
        s += (40 if result == "first" else 41)*step
        step *= 2
    return engine, trace


def verify(word, slack=0, mode="cut", backend="auto"):
    require_runner(backend)
    if slack < 0 or mode not in ("cut", "trim", "continue"):
        raise ValueError("invalid slack or mode")
    m = 3*len(word)+slack
    depths = ranks(m+4, backend)
    h, cut = boundary(depths, m)
    row = compile_row(word, backend, None if mode == "continue" else cut, mode == "trim")
    engine, trace = observe(row, h+2, backend)
    for j, bit in enumerate(word):
        r = trace[3*j]
        markers = (depths[3*j], depths[3*j+2])
        if bit == "1":
            markers = markers[::-1]
        if (r.first.marker, r.second.marker) != markers or r.first.data == r.second.data:
            raise AssertionError(("wrong marker order", j, r))
    body = "".join(b+b+"0" for b in word)
    predicted = ["first" if c == "1" else "second" for c in body]
    predicted.extend(["second"]*(h+1-len(body)))
    predicted.append("second" if mode == "continue" else "tie")
    if [r.result for r in trace] != predicted:
        raise AssertionError((word, predicted, trace))
    if mode != "continue" and trace[-1].first.marker != cut:
        raise AssertionError("wrong tie site")
    return engine, cut, trace


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=(0, 1, 2, 3), default=1)
    parser.add_argument("--slack", type=int, default=0)
    parser.add_argument("--mode", choices=("cut", "trim", "continue"), default="cut")
    parser.add_argument("--backend", default="auto")
    opt = parser.parse_args()
    for cells in product("01", repeat=opt.bits):
        bits = "".join(cells)
        name, gap, actual = verify(bits, opt.slack, opt.mode, opt.backend)
        print(name, bits, opt.mode, gap, [(r.first.clock, r.second.clock, r.first.data,
              r.second.data, r.result) for r in actual], actual[-1].tick, flush=True)
