"""Route two physical digits to a generated address and its actual payload."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
import re
from pathlib import Path
from typing import NamedTuple
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock as clock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

chain, transfer = clock.chain, clock.transfer
TILE = f"{0xcae2d4f46:036b}"[::-1]
CODE = "210233200"
FMT = ((0x26e857a1aa736cc37c7f91c0da0cfc, 0x226e857a1aa736cc37c7f91c0da0cfc),
       (0x13d24104cd45a6c37c7f91c0da0cfc, 0x37bd24104cd45a6c37c7f91c0da0cfc))


class Flight(NamedTuple):
    engine: str
    taps: tuple
    entry: int
    switch: int
    ready: int
    selectors: str
    payloads: str
    rounds: int
    last: int


@lru_cache(maxsize=1)
def pages():
    """Read the same compact command library checked in Lean."""
    src = transfer.wave.REPO_ROOT / "Rule30" / "BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionAtlas.lean"
    values = tuple(int(h, 16) for h in re.findall(r"=> (0x[0-9a-f]+)", src.read_text()))
    if len(values) != 16:
        raise AssertionError("incomplete transition library")
    return values


def commands(g, h):
    if g not in range(16) or h not in range(16):
        raise ValueError("each truth table must be one hexadecimal digit")
    word = pages()[h] >> (88*g)
    return "".join(str((word >> (2*i)) & 3) for i in range(44))


def autonomous_prefix(code):
    """Invert one finite drive and the ensuing 302 clock. No operand is used."""
    head = "30002"*20+code
    size = len(head)
    seq = head+"302"
    west, near = (sum(((int(p) >> j) & 1) << i for i, p in enumerate(seq))
                  for j in range(2))
    data = []
    for _ in range(36*(size+2)):
        data.append(str(near & 1))
        above = (near >> 1) | (((near >> size) & 1) << (size+2))
        west, near = above ^ (near | west), west
    return "".join(reversed(data))


def verify_library(backend="auto", check=None):
    """Native single-orbit tests for each of four possible settled input records."""
    cases = 0
    for g, h in product(range(16), repeat=2) if check is None else check:
        west = autonomous_prefix(commands(g, h))
        anchor = -12*144
        for b, v in product(range(2), repeat=2):
            a = (33484251 if b else 1651507)+(v << 26)
            tail = f"{(g*911+h*47+b+2*v)%65536:016b}"
            x = join(Row(f"{a:027b}"[::-1]+tail), 0, west, -6-anchor)
            tests = [(144, anchor-144-36, 42)]
            tests += [(t, anchor-t, 122) for t in range(300, 325, 6)]
            engine, out = sample(x, tests, backend=backend)
            if out[0] != TILE+"001111":
                raise AssertionError("wall")
            c = clock.binary.apply(g, b, v)
            d = clock.binary.apply(h, b, v)
            for i, line in enumerate(out[1:]):
                if chain.state(line) != FMT[c][d ^ (i % 2)]:
                    raise AssertionError(("table", g, h, b, v, i))
            cases += 1
    return engine, cases


def patch(row, edge, start, gate, w, code, backend):
    """Compile once from a fixed debit alternative, then invert the hierarchy wall."""
    seq = "".join(map(str, clock.binary.load(w)))+"0"*32+clock.FINITE[gate]+"30002"*28+code
    end = start+len(seq)
    _, stream = sample(row, [(i, edge+i, 2) for i in range(end)], backend=backend)
    first, second = (chain.state("".join(q[j] for q in stream)) for j in (0, 1))
    mask = (1 << end)-1
    bits = []
    for t, pair in enumerate(seq, start):
        for value in (int(pair) >> 1, int(pair) & 1):
            delta = chain.prefix(first | second, end)
            bit = value ^ ((delta >> t) & 1)
            bits.append(str(bit))
            first, second = delta ^ (mask if bit else 0), first
    line = [f"{n:0{end}b}"[::-1] for n in (first, second)]
    drive = "".join(str(int(a)+2*int(b)) for a, b in zip(*line))
    target = TILE*(end+2)+"001111"
    west = transfer.inverse(drive, target, backend=backend)
    return west+"".join(reversed(bits))


def join(row, edge, west, translation):
    start = edge-len(west)-translation
    left = "".join(TILE[(start-1-k) % 36] for k in range(36))
    if west[:72] != "".join(TILE[(start+k) % 36] for k in range(72)):
        raise AssertionError("wrong absolute period-36 phase")
    if not row.start <= edge <= row.start+len(row.data):
        raise AssertionError("outside the supplied arithmetic input")
    return Row(west+row.data[edge-row.start:], start, left, row.right)


def observe(y, date, start, switch, o, taps, word, debit, b, v, c, h, rounds, far, backend, bank):
    d = taps[-1]
    anchor = o+d-6
    ready = switch+156
    probes = [(date, o-date, d+1), (start, o-start+d, 4),
              (start+95, o-start-95+d, 27), (start+195, o-start-195+d, 75),
              (switch, anchor-switch-36, 42)]
    for i in range(rounds+1):
        t = ready+6*i
        probes.extend([(t, anchor-t, 122), (t+1, anchor-t-1+115, 10),
                       (t+2, anchor-t-2+115, 10)])
    if far:
        high = 6185 if c else 1706
        at = ready+12*(high-122)
        probes.extend((at+j, anchor-at-j, high+1) for j in (0, 12, 24))
    delay = 12*6063+24*5881
    if bank:
        far_address = 6185 if c else 1706
        for k in range(8):
            at = ready+delay+6*k
            probes.extend([(at, anchor-at, 6332),
                           (at+1, anchor-at-1+far_address, 1),
                           (at+2, anchor-at-2+far_address+2, 2),
                           (at+3, anchor-at-3+far_address+3, 1)])
    engine, raw = clock.probe(y, probes, backend)
    if chain.port.bits(raw[0], taps[:-1]) != word or int(raw[0][d]) != debit:
        raise AssertionError("arithmetic inputs")
    if raw[1] != f"110{b}" or raw[4] != TILE+"001111":
        raise AssertionError("entry or handover")
    for line in raw[2:4]:
        if int(line[3]) != b or int(line[26]) != v:
            raise AssertionError("retained pair")
    for m, lane in enumerate(clock.LANES):
        if int(raw[3][lane]) != (m >> (b+2*v)) & 1:
            raise AssertionError("decoder")
    for i in range(rounds+1):
        at, next1, next2 = raw[5+3*i:8+3*i]
        d1 = h ^ (i % 2)
        if chain.state(at) != FMT[c][d1]:
            raise AssertionError(("bank", c, d1, i))
        if i >= 2:
            a = 0 if c else 6
            if int(next1[a+2]) != 1-d1 or int(next2[a+3]) != (d1 & (1-int(next1[a+3]))):
                raise AssertionError("physical consumer")
    if far:
        begin = 5+3*(rounds+1)
        f, g, k = raw[begin:begin+3]
        if f != k or f[:-1] != g[:-1] or f[-1] == g[-1]:
            raise AssertionError(("third digit", high))
    if bank:
        rows = raw[-32:]
        d1, e = h, int(rows[0][far_address])
        for k in range(8):
            line, a, b, r = rows[4*k:4*k+4]
            carry = d1 & c
            written = e ^ carry
            if (int(line[65]), int(line[121]), int(line[6198]), int(line[6331])) != (c, d1, e, written):
                raise AssertionError("stationary observations")
            if line[far_address-2:far_address+1] != f"{carry}0{e}":
                raise AssertionError("masked third-digit update")
            if int(a) != written or int(b[0]) != 1-written or int(r) != (written & (1-int(b[1]))):
                raise AssertionError("subsequent controlled write")
            e ^= d1
            d1 ^= 1
    return engine, max(t for t, _, _ in probes)


def verify(gate=10, w=1, *, deep=False, rounds=32, far=False, backend="auto", pair=None, bank=False):
    if gate not in range(16) or w not in range(2) or rounds < 2:
        raise ValueError("four-bit gate, binary operand and at least two rounds required")
    _, taps, o, date, s, arms, words, polarity = chain.sources(deep, backend)
    d = taps[-1]
    u, _, _ = transfer.reference(taps, backend)
    ops = ("stay",)*((s+5-u) % 4)
    start = s+5+3*len(ops)
    code = CODE if pair is None else commands(*pair)
    switch = start+195+len(code)
    edge = o+d-2*start
    translation = o+d-6+12*switch
    selectors, payloads, last = "", "", 0
    for v, word in enumerate(words):
        pre = chain.compile_patch(arms[word, 0], o+d-2*s, s, ops, backend=backend)
        ref = chain.replace(arms[word, 0], edge, pre)
        west = patch(ref, edge, start, gate, w, code, backend)
        for j in range(2):
            debit = polarity ^ j
            row = chain.replace(arms[word, debit], edge, pre)
            y = join(row, edge, west, translation)
            b = j & v
            h = clock.binary.apply(gate, b, w)
            c, phase = ((b, h) if pair is None else
                        tuple(clock.binary.apply(m, b, h) for m in pair))
            engine, t = observe(y, date, start, switch, o-translation, taps, word, debit,
                                b, h, c, phase, rounds, far, backend, bank)
            selectors += str(c)
            payloads += str(phase)
            last = max(t, last)
    return Flight(engine, taps, start, switch, switch+156, selectors, payloads, rounds, last)


def rebuild(path):
    """Check that the SIMD output regenerates all entries in the Lean atlas."""
    pairs = {}
    for line in Path(path).read_text().splitlines():
        a, b, seq, n = line.split()
        if int(n) != 14:
            raise ValueError("use the length-14 search")
        g, h = int(a), int(b)
        # Ten three-tick clocks toggle the payload. Six five-tick
        # decrements complement the incoming high digit alone.
        swap = lambda y: ((y & 5) << 1) | ((y & 10) >> 1)
        pairs.setdefault((g, 15-h), seq+"302"*10)
        pairs.setdefault((swap(g), swap(h)), "30002"*6+seq)
    if len(pairs) != 256 or any(commands(*key) != code for key, code in pairs.items()):
        raise AssertionError("search differs from the checked command library")
    return len(pairs)


def charged_words():
    """Canonical prefixes after settling, bit 0 at D."""
    src = transfer.wave.REPO_ROOT / "Rule30" / "BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCharge.lean"
    values = re.findall(r"=> 0x([0-9a-f]+)", src.read_text())
    if len(values) != 4:
        raise AssertionError("missing charged prefix")
    return tuple(f"{int(value, 16):06180b}"[::-1] for value in values)


def verify_phase(g=15, h=1, backend="auto", bank=False):
    """Start at the proved synchronized prefix, then compare both timing choices."""
    phases = ["", ""]
    anchor = -12*204
    for n in (0, 1):
        west = autonomous_prefix("30002"*(12*n)+commands(g, h))
        for b, v in product(range(2), repeat=2):
            seed = charged_words()[2*b+v]
            row = join(Row(seed), 0, west, -6-anchor)
            switch = 144+60*n
            c, d = (clock.binary.apply(cmd, b, v) for cmd in (g, h))
            high = 6185 if c else 1706
            base = 360+(213900 if bank else 12*(high-122))
            probes = [(switch-44, anchor+6-switch+44, 6180),
                      (switch, anchor-switch-36, 42), (360, anchor-360, 122)]
            visits = range(base, base+48, 12)
            probes += [(t, anchor-t+high-2, 3) for t in visits]
            if bank:
                probes += [(t+1, anchor-t-1+high, 1) for t in visits]
            engine, out = clock.probe(row, probes, backend)
            if out[:2] != [seed, TILE+"001111"] or chain.state(out[2]) != FMT[c][d]:
                raise AssertionError(("synchronization", b, v, n))
            phases[n] += out[3][-1]
            for k, line in enumerate(out[3:7]):
                if int(line[-1]) != (int(out[3][-1]) ^ (k % 2)):
                    raise AssertionError("third digit failed to flip")
                if bank and line[:2] != f"{c & d}0":
                    raise AssertionError("third-digit write inputs")
                if bank and int(out[7+k]) != (int(line[-1]) ^ (c & d)):
                    raise AssertionError("third-digit write output")
    if any(i == j for i, j in zip(*phases, strict=True)):
        raise AssertionError("timing change did not reverse phase")
    return engine, tuple(phases)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--gate", type=lambda a: int(a, 16), default=10)
    p.add_argument("--operand", type=int, default=1)
    p.add_argument("--backend", default="auto")
    p.add_argument("--deep", action="store_true")
    p.add_argument("--far", action="store_true")
    p.add_argument("--rounds", type=int, default=32)
    p.add_argument("--phase", action="store_true")
    p.add_argument("--library", action="store_true")
    p.add_argument("--bank", action="store_true")
    p.add_argument("--pair", nargs=2, metavar=("ADDRESS", "PAYLOAD"), type=lambda x: int(x, 16))
    p.add_argument("--rebuild", metavar="SEARCH_OUTPUT")
    a = p.parse_args()
    if a.rebuild:
        print(rebuild(a.rebuild))
        return
    if a.phase:
        print(verify_phase(*(a.pair or (15, 1)), backend=a.backend, bank=a.bank))
        return
    if a.library:
        print(verify_library(a.backend))
        return
    print(verify(a.gate, a.operand, deep=a.deep, rounds=a.rounds, far=a.far, backend=a.backend, pair=a.pair, bank=a.bank))


if __name__ == "__main__":
    main()
