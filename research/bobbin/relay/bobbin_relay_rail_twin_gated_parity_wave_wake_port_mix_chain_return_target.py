"""Drive independent XOR writes with one live accumulator, then retain it."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return as transfer
from research.general.orbits.orbits import sample

chain = transfer.chain
PLAN = transfer.PLAN


class Result(NamedTuple):
    backend: str
    taps: tuple
    contact: int
    mixing: int
    targets: str
    times: tuple
    updates: tuple
    increments: int
    terminal: int
    stored: str


def commands(w):
    """The same seven instructions prepare a target for either control."""
    if w not in (0, 1):
        raise ValueError("binary operand required")
    selected = "flip" if w else "stay"
    return selected, "stay", "flip", selected, "flip", "flip", "flip"


def script(start, phase, targets, loops):
    if not targets or set(targets)-set("01") or loops < 0:
        raise ValueError("nonempty binary target word and nonnegative loop count required")
    pad = (start+5+3*(len(PLAN)+7*len(targets))-phase) % 4
    first = start+5+3*(len(PLAN)+pad)
    times = tuple(first+21*(i+1) for i in range(len(targets)))
    ops = PLAN+("stay",)*pad
    ops += tuple(op for w in targets for op in commands(int(w)))
    ops += ("flip",)*(4*loops)
    return ops, times


def inspect(y, o, d, contact, s, ops, times, targets, w, debit, expected, taps,
            template, p, rounds, backend):
    end = s+5+3*len(ops)
    probes = [(contact, o-contact, d+1)]
    probes += [(i, o-i+d-2, 11) for i in range(s, end+2)]
    probes.append((end, o+3-end, d+1))
    for j in range(1, rounds+1):
        t = end+2*p*j
        probes += [(i, o-i+d+3, 4) for i in (t, t+3, t+p, t+p+3)]
    order = sorted(range(len(probes)), key=lambda i: probes[i][0])
    engine, rows = sample(y, [probes[i] for i in order], backend=backend)
    raw = [None]*len(order)
    for i, row in zip(order, rows, strict=True):
        raw[i] = row
    arrival = raw[0]
    if chain.port.bits(arrival, taps[:-1]) != w or int(arrival[d]) != debit:
        raise AssertionError("damaged arithmetic or lower-word load")
    strip = raw[1:end-s+3]
    seat = raw[end-s+3]
    if seat[:d] != template[:d] or seat[d] != str(expected):
        raise AssertionError("incorrect permanent installation")
    value = expected
    for j, op in enumerate(ops):
        a = 5+3*j
        if strip[a][2:6] != "110"+str(value):
            raise AssertionError(("program", j, strip[a]))
        if tuple(chain.state(row[:2]) for row in strip[a:a+3]) != chain.COMMANDS[op]:
            raise AssertionError(("command pairs", j))
        value = chain.execute(op, value)
    outputs = []
    for t, bit in zip(times, targets, strict=True):
        w = int(bit)
        initial = strip[t-s][2:]
        if initial != f"110{expected}1{expected}{expected}0{w}":
            raise AssertionError(("target", t, initial))
        new = strip[t-s+1][10]
        if new != str(w ^ expected):
            raise AssertionError(("write", t))
        outputs.append(new)
    counter = expected+2*int(targets[-1])
    for j in range(end-times[-1]+2):
        row = strip[times[-1]-s+j]
        if int(row[5])+2*int(row[10]) != (counter+j) % 4:
            raise AssertionError(("counter", j, row))
    history = raw[end-s+4:]
    for i in range(0, len(history), 4):
        a, b, c, e = history[i:i+4]
        if (a[0], b[3], c[0], e[3]) != tuple(map(str, (expected, 1-expected, 1-expected, expected))):
            raise AssertionError("missing permanent accumulator")
    return engine, seat[d], outputs


def verify(targets="010", loops=4, *, rounds=32, deep=False, backend="auto"):
    if rounds < 1:
        raise ValueError("at least one full readout required")
    _, taps, o, date, s, arms, words, polarity = chain.sources(deep, backend)
    d = taps[-1]
    u, template, p = transfer.reference(taps, backend)
    ops, times = script(s, u, targets, loops)
    end = times[-1]+12*loops
    h, goal = transfer.terminal_row(o, end, d, template)
    edge = o-2*s+d
    digits, writes = "", [""]*len(times)
    for v, word in enumerate(words):
        patch = chain.compile_patch(arms[word, 0], edge, s, ops, backend=backend)
        ref = chain.replace(arms[word, 0], edge-len(patch), patch)
        west = transfer.construct(ref, h, end, goal, backend)
        for j in (0, 1):
            debit = polarity ^ j
            row = chain.replace(arms[word, debit], edge-len(patch), patch)
            y = transfer.insert(row, h, west)
            engine, b, outputs = inspect(y, o, d, date, s, ops, times, targets,
                                         word, debit, j & v, taps, template, p, rounds, backend)
            digits += b
            for i, bit in enumerate(outputs):
                writes[i] += bit
    return Result(engine, taps, date, s, targets, times, tuple(writes), 12*loops+1, end, digits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="?", default="010")
    parser.add_argument("--loops", type=int, default=4)
    parser.add_argument("--rounds", type=int, default=32)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--deep", action="store_true")
    args = parser.parse_args()
    print(verify(args.targets, args.loops, rounds=args.rounds, deep=args.deep, backend=args.backend))


if __name__ == "__main__":
    main()
