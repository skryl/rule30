"""Carry a physical target write into the next accumulator on a single orbit."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target as target
from research.general.orbits.orbits import sample

transfer = target.transfer
chain = transfer.chain


class Result(NamedTuple):
    backend: str
    taps: tuple
    mixing: int
    operands: str
    writes: tuple
    end: int
    stored: str
    interventions: int


def schedule(t, operands):
    """Tick and value for each material ray, from east to west."""
    if not operands or set(operands)-set("01"):
        raise ValueError("nonempty binary operands required")
    for digit in operands:
        for op in target.commands(int(digit)):
            for pair in chain.COMMANDS[op]:
                yield t, pair >> 1
                yield t, pair & 1
                t += 1
        for bit in (0, 1, 0, 1, 1):
            yield t, bit
        t += 6


def prepare(row, h, start, operands, goal, backend):
    """Work west on the material rays. Independent of every debit and computed bit."""
    end = start+27*len(operands)
    return compile_west(row, h, end, schedule(start, operands), goal, backend)


def compile_west(row, h, end, events, goal, backend):
    """Compile material assignments and attach the recurring register."""
    _, stream = sample(row, [(i, h+i, 2) for i in range(end)], backend=backend)
    first, second = (chain.state("".join(q[j] for q in stream)) for j in (0, 1))
    mask = (1 << end)-1
    bits = []
    for t, value in events:
        delta = chain.prefix(first | second, end)
        bit = value ^ ((delta >> t) & 1)
        bits.append(str(bit))
        first, second = delta ^ (mask if bit else 0), first
    line = [f"{n:0{end}b}"[::-1] for n in (first, second)]
    drive = "".join(str(int(a)+2*int(b)) for a, b in zip(*line))
    west = transfer.inverse(drive, goal, backend=backend)
    q = -908-h+len(bits)+len(west)
    if west[:56] != "".join(str(transfer.wave.band(0, q+23-i)) for i in range(56)):
        raise AssertionError("wrong absolute western phase")
    return west+"".join(reversed(bits))


def inspect(y, o, d, start, operands, initial, template, p, rounds, intervene, backend):
    probes = []
    for i in range(len(operands)):
        t, z = start+27*i, o+7*i
        probes.extend([(t, z-t+d, 4), (t+21, z-t-21+d-5, 14),
                       (t+22, z-t-22+d+8, 1)])
    end = start+27*len(operands)
    s = o+7*len(operands)+3
    tail = [(end, s-end, d+1)]
    tail += [(t, s-t+d, 1) for t in range(end+p, end+2*p*rounds+1, p)]
    engine, raw = sample(y, probes+tail, backend=backend)
    updates = []
    value = initial
    for i, digit in enumerate(operands):
        begin, hit, updated = raw[3*i:3*i+3]
        if begin != f"110{value}" or hit != f"11010110{value}1{value}{value}0{digit}":
            raise AssertionError(("damaged transfer", i, begin, hit))
        value ^= int(digit)
        if updated != str(value):
            raise AssertionError(("wrong XOR", i, updated))
        updates.append(updated)

    def stored(history, bit):
        return (history[0] == template[:d]+str(bit) and
                all(x == str(bit ^ (j % 2)) for j, x in enumerate(history[1:], 1)))

    if not stored(raw[len(probes):], value):
        raise AssertionError("failed permanent readout")
    if intervene:
        for tick, site, _ in probes[2::3]:
            _, changed = sample(y, tail, flip=(tick, site), backend=backend)
            if not stored(changed, 1-value):
                raise AssertionError(("ineffective intervention", tick, site))
    return engine, updates, str(value)


def verify(operands="1011", *, deep=False, rounds=16, intervene=False, backend="auto"):
    if rounds < 1:
        raise ValueError("positive repetition count required")
    if not operands or set(operands)-set("01"):
        raise ValueError("binary operands required")
    operands += "0"*((-len(operands)) % 4)
    _, taps, o, _, s, arms, words, polarity = chain.sources(deep, backend)
    d = taps[-1]
    u, template, p = transfer.reference(taps, backend)
    pad = (s+5+3*len(transfer.PLAN)-u) % 4
    ops = transfer.PLAN+("stay",)*pad
    start = s+5+3*len(ops)
    end = start+27*len(operands)
    h = o+d-2*start
    h2, goal = transfer.terminal_row(o+7*len(operands), end, d, template)
    if h2 != h-47*len(operands):
        raise AssertionError("wrong material pitch")
    letters, writes = "", [""]*len(operands)
    for v, word in enumerate(words):
        patch = chain.compile_patch(arms[word, 0], o+d-2*s, s, ops, backend=backend)
        ref = chain.replace(arms[word, 0], h, patch)
        west = prepare(ref, h, start, operands, goal, backend)
        for j in (0, 1):
            row = chain.replace(arms[word, polarity ^ j], h, patch)
            y = transfer.insert(row, h, west)
            engine, updates, digit = inspect(y, o, d, start, operands, j & v,
                                              template, p, rounds, intervene, backend)
            for i, b in enumerate(updates):
                writes[i] += b
            letters += digit
    return Result(engine, taps, s, operands, tuple(writes), end, letters,
                  4*len(operands) if intervene else 0)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("operands", nargs="?", default="1011")
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--intervene", action="store_true")
    parser.add_argument("--rounds", type=int, default=16)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(verify(args.operands, deep=args.deep, rounds=args.rounds,
                 intervene=args.intervene, backend=args.backend))


if __name__ == "__main__":
    main()
