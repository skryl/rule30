"""Program the high digit, preserve the low digit, then count down every five ticks."""
from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_binary as binary
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

relay = binary.relay
chain = binary.chain
transfer = binary.transfer
TAIL = "00101000100110101111011001011011"
CLOCK = "30002"
LANES = (2, 30, 44, 38, 40, 5, 53, 41, 32, 29, 3, 74, 26, 31, 46, 0)
FINITE = (
    "0000000320000",
    "0000000320302",
    "0000000003200",
    "0000000003002",
    "0000000302320",
    "0000000000320",
    "0000000032302",
    "0000003020032",
    "0000030023020",
    "3000203203020",
    "0000032030002",
    "0000000032000",
    "0000000030232",
    "0030002302320",
    "0003200320320",
    "0000000000032",
)
CONTINUOUS = (
    "000000000032032302",
    "000000302003023020",
    "000000000003230020",
    "000000000030203232",
    "000003023232030002",
    "000000302003002320",
    "003230023232030002",
    "000000030203023020",
    "000000320030230020",
    "032302003000002320",
    "000000302003002320",
    "000000320003020032",
    "000000000032030232",
    "000003000203002320",
    "000000320302032302",
    "000000000032000032",
)


class Counts(NamedTuple):
    backend: str
    taps: tuple
    gate: int
    operand: int
    loaded: int
    active: int
    initial: str
    decrements: int
    final: int
    stored: str


def automatic(gate, w):
    """Construct the first 384 western sites by inverting temporal columns."""
    if gate not in range(16) or w not in range(2):
        raise ValueError("four-bit selector and one-bit input required")
    encoding = w ^ (gate == 5)
    seq = "".join(map(str, binary.load(encoding)))+"0"*32+CONTINUOUS[gate]+CLOCK
    west, near = (sum((int(p) >> j & 1) << i for i, p in enumerate(seq)) for j in (0, 1))
    data = []
    for i in range(416):
        data.append(str(near & 1))
        ahead = (near >> 1) | (((near >> 60) & 1) << 64)
        west, near = ahead ^ (near | west), west
    if "".join(data[384:]) != TAIL:
        raise AssertionError("not the fixed period-32 west")
    return "".join(reversed(data[:384]))


def probe(row, windows, backend):
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, rows = sample(row, [windows[i] for i in order], backend=backend)
    reads = [None]*len(order)
    for i, r in zip(order, rows, strict=True):
        reads[i] = r
    return engine, reads


def output_windows(base, start, steps):
    views = [(t, base-t, 75) for t in range(start, start+5*steps+1, 5)]
    views += [(t+1, base+31-t, 1) for t in range(start+20, start+5*steps+1, 5)]
    return views


def count(reads, z, steps):
    for j, r in enumerate(reads[:steps+1]):
        u, v = int(r[3]), int(r[26])
        if u+2*v != (z-j) % 4:
            raise AssertionError(("digits", z, j, u, v))
        if j >= 20:
            for mask, lane in enumerate(LANES):
                if int(r[lane]) != ((mask >> (u+2*v)) & 1):
                    raise AssertionError(("decoder", z, j, mask, lane))
        if j >= 4:
            if r[30:33] != f"{int((u|v)==0)}{(1-u)|v}{u&v}":
                raise AssertionError(("zero gate", z, j, r[30:33]))
            if reads[steps+1+j-4] != str(v):
                raise AssertionError(("subsequent write", z, j))


def observe(gate, b, w, suffix, steps, backend):
    row = Row(automatic(gate, w)+f"110{b}"+suffix, -384, TAIL)
    windows = [(10, -10, 9), (100, -516, 416), (105, -521, 416)]
    windows += output_windows(0, 100, steps)
    engine, reads = probe(row, windows, backend)
    if reads[0] != f"110{b}1{b}{b}0{w ^ (gate == 5)}" or reads[1] != reads[2]:
        raise AssertionError("counter initialization or recurrence")
    z = b+2*binary.apply(gate, b, w)
    count(reads[3:], z, steps)
    return engine


def verify_auto(steps=256, backend="auto"):
    if steps < 1:
        raise ValueError("positive decrement count required")
    for gate, b, w in product(range(16), range(2), range(2)):
        suffix = f"{(gate*3109+131*b+41*w) % 65536:016b}"
        engine = observe(gate, b, w, suffix, steps, backend)
    return engine, 64, steps, 100+5*steps+int(steps >= 4)


def events(start, gate, w, steps):
    command = "".join(map(str, binary.load(w)))+"0"*32+FINITE[gate]+CLOCK*(8+steps)
    for t, p in enumerate(command, start):
        yield t, int(p) >> 1
        yield t, int(p) & 1


def verify(gate=2, w=1, *, loops=16, deep=False, backend="auto"):
    if gate not in range(16) or w not in range(2) or loops < 0:
        raise ValueError("invalid selector, operand or duration")
    _, taps, o, date, s, arms, words, polarity = chain.sources(deep, backend)
    d = taps[-1]
    u, template, p = transfer.reference(taps, backend)
    ops = ("stay",)*((s+5-u) % 4)
    start = s+5+3*len(ops)
    steps = 4*loops+1
    end = start+95+5*steps
    edge = o+d-2*start
    h, goal = transfer.terminal_row(o, end, d, template)
    if h != edge-2*(end-start):
        raise AssertionError("material pitch")
    initial, stored = "", ""
    for v, word in enumerate(words):
        patch = chain.compile_patch(arms[word, 0], o+d-2*s, s, ops, backend=backend)
        ref = chain.replace(arms[word, 0], edge, patch)
        west = relay.compile_west(ref, edge, end, events(start, gate, w, steps), goal, backend)
        for j in range(2):
            debit = polarity ^ j
            row = chain.replace(arms[word, debit], edge, patch)
            y = transfer.insert(row, edge, west)
            probes = [(date, o-date, d+1), (start, o-start+d, 4),
                      (start+10, o-start-10+d, 9)]
            probes += output_windows(o+d, start+95, steps)
            probes += [(end, o+3-end, d+1)]
            probes += [(t, o+3-t+d, 1) for t in range(end+p, end+33*p, p)]
            engine, raw = probe(y, probes, backend)
            b = j & v
            if chain.port.bits(raw[0], taps[:-1]) != word or int(raw[0][d]) != debit:
                raise AssertionError("input load")
            if raw[1] != f"110{b}" or raw[2] != f"110{b}1{b}{b}0{w}":
                raise AssertionError("target load")
            z = b+2*binary.apply(gate, b, w)
            count(raw[3:-33], z, steps)
            if raw[-33] != template[:d]+str(1-b):
                raise AssertionError("complemented low digit")
            if any(int(x) != (b ^ (i % 2)) for i, x in enumerate(raw[-32:])):
                raise AssertionError("permanent recall")
            initial += str(z)
            stored += raw[-33][d]
    return Counts(engine, taps, gate, w, start+10, start+95, initial, steps, end, stored)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gate", type=lambda v: int(v, 16), default=2)
    parser.add_argument("--operand", type=int, default=1)
    parser.add_argument("--loops", type=int, default=16)
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--autonomous", type=int, metavar="STEPS")
    a = parser.parse_args()
    if a.autonomous:
        print(verify_auto(a.autonomous, a.backend))
    else:
        print(verify(a.gate, a.operand, loops=a.loops, deep=a.deep, backend=a.backend))


if __name__ == "__main__":
    main()
