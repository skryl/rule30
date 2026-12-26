"""All binary gates on a physical accumulator. Each slot advances seven lanes."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_relay as relay
from research.general.orbits.orbits import sample

transfer = relay.transfer
chain = relay.chain
PLAN = "e786"
TARGETS = "0111"
HEADERS = (
    "1110010100000",
    "1001110101100",
    "1110001110000",
    "0101001010100",
    "0010110000010",
    "0000110000000",
    "1101000000000",
    "1101000001000",
    "1101010110000",
    "1000110100000",
    "1100001001000",
    "1010111001110",
    "0101001100100",
    "1011110010110",
    "0000101010100",
    "1101010100000",
)


class Result(NamedTuple):
    backend: str
    taps: tuple
    start: int
    plan: str
    operands: str
    outputs: tuple
    end: int
    stored: str
    interventions: int


def apply(mode, b, w):
    return (mode >> (2*b+w)) & 1


def load(w):
    return (0, 3, 0, 2, 0, 0, 0, 0, 0, 0) if w else (0, 0, 0, 3, 0, 2, 0, 0, 0, 0)


def schedule(t, plan, operands):
    for op, value in zip(plan, operands, strict=True):
        for pair in load(int(value)):
            yield t, pair >> 1
            yield t, pair & 1
            t += 1
        for b in reversed(HEADERS[int(op, 16)]):
            yield t, int(b)
        t += 10


def source(plan, operands, deep, backend):
    _, taps, o, date, s, arms, words, polarity = chain.sources(deep, backend)
    d = taps[-1]
    u, template, p = transfer.reference(taps, backend)
    pad = (s+5+3*len(transfer.PLAN)-u) % 4
    ops = transfer.PLAN+("stay",)*pad
    start = s+5+3*len(ops)
    end = start+20*len(plan)
    h = o+d-2*start
    h2, goal = transfer.terminal_row(o+7*len(plan), end, d, template)
    if h2 != h-33*len(plan):
        raise AssertionError("material pitch")
    for v, word in enumerate(words):
        patch = chain.compile_patch(arms[word, 0], o+d-2*s, s, ops, backend=backend)
        ref = chain.replace(arms[word, 0], h, patch)
        events = schedule(start, plan, operands)
        west = relay.compile_west(ref, h, end, events, goal, backend)
        for j in (0, 1):
            debit = polarity ^ j
            row = chain.replace(arms[word, debit], h, patch)
            y = transfer.insert(row, h, west)
            yield y, o, start, end, taps, date, word, debit, j & v, template, p


def verify(plan=PLAN, operands=TARGETS, *, deep=False, rounds=16, intervene=False, backend="auto"):
    if not plan or len(plan) != len(operands) or set(operands)-set("01") or rounds < 1:
        raise ValueError("one binary operand per gate and positive rounds required")
    if set(plan.lower())-set("0123456789abcdef"):
        raise ValueError("use hexadecimal truth tables")
    pad = (-len(plan)) % 4
    plan, operands = plan+"c"*pad, operands+"0"*pad
    letters, writes = "", [""]*len(plan)
    for y, o, start, end, taps, date, word, debit, b, template, p in source(
            plan, operands, deep, backend):
        d = taps[-1]
        probes = [(date, o-date, d+1)]
        for i in range(len(plan)):
            t, z = start+20*i, o+7*i
            probes.extend([(t, z-t+d, 4), (t+10, z-t-10+d-13, 24),
                           (t+11, z-t-11+d+8, 1), (t+20, z-t-20+d+7, 4)])
        z = o+7*len(plan)+3
        probes += [(end, z-end, d+1)]
        probes += [(t, z-t+d, 1) for t in range(end+p, end+2*p*rounds+1, p)]
        engine, raw = sample(y, probes, backend=backend)
        if chain.port.bits(raw[0], taps[:-1]) != word or int(raw[0][d]) != debit:
            raise AssertionError("damaged contact")
        for i, (op, digit) in enumerate(zip(plan, operands)):
            mode, w = int(op, 16), int(digit)
            a, panel, changed, result = raw[4*i+1:4*i+5]
            expect = HEADERS[mode]+f"110{b}1{b}{b}0{w}"
            if a != f"110{b}" or panel[:22] != expect or int(changed) != b ^ w:
                raise AssertionError(("input", i, b, w, panel))
            if intervene:
                t, site, _ = probes[4*i+3]
                _, (alternative,) = sample(y, [probes[4*i+4]], flip=(t, site), backend=backend)
                if alternative != "110"+str(apply(mode, b, 1-w)):
                    raise AssertionError(("counterfactual XOR", i))
            b = apply(mode, b, w)
            if result != f"110{b}":
                raise AssertionError(("gate", i, b, result))
            writes[i] += str(b)
        seat, *replay = raw[4*len(plan)+1:]
        if seat != template[:d]+str(b) or any(int(x) != (b ^ (j % 2))
                                             for j, x in enumerate(replay, 1)):
            raise AssertionError("permanent readout")
        letters += str(b)
    return Result(engine, taps, start, plan, operands, tuple(writes), end, letters,
                  4*len(plan) if intervene else 0)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("plan", nargs="?", default=PLAN)
    parser.add_argument("operands", nargs="?", default=TARGETS)
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--intervene", action="store_true")
    parser.add_argument("--rounds", type=int, default=16)
    parser.add_argument("--backend", default="auto")
    print(verify(**vars(parser.parse_args())))


if __name__ == "__main__":
    main()
