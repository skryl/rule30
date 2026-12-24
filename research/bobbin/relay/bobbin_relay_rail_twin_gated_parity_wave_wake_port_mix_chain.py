"""Independent launch replay for the reset AND, instructions and raw parity chain."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port as port
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Tuples of two-bit commands. Bit zero is lane D-2, bit one is D-1.
COMMANDS = {"stay": (0, 3, 2), "flip": (0, 0, 0), "zero": (1, 1, 0), "one": (1, 2, 0)}
PLAN = ("stay", "flip", "stay", "flip", "zero", "one", "flip", "one", "stay")


class Output(NamedTuple):
    backend: str
    taps: tuple
    words: tuple
    bit: int
    contact: int
    start: int
    truth: tuple
    degree: int
    chain_replays: int


def state(bits):
    return int(bits[::-1], 2)


def step(block, q):
    """Independent packed four-lane rule."""
    return ((block*4+q) ^ ((block*2+(q >> 1)) | block)) & 15


def execute(op, value):
    return {"stay": value, "flip": 1-value, "zero": 0, "one": 1}[op]


def prefix(bits, width):
    """Bit t is the cumulative XOR over all bits strictly below t."""
    mask = (1 << width) - 1
    bits = (bits << 1) & mask
    stride = 1
    while stride < width:
        bits ^= bits << stride & mask
        stride *= 2
    return bits


def replace(row, start, data):
    """Change a contiguous slice at tick zero and preserve the absolute tails."""
    i = start - row.start
    if i < 0 or i + len(data) > len(row.data):
        raise ValueError("trial patch exceeds the explicit launch")
    return Row(row.data[:i]+data+row.data[i+len(data):], row.start, row.left, row.right)


def compile_patch(row, h, s, plan, backend="auto"):
    """Solve the eastgoing columns, using one fixed debit alternative.

    At tick s the two inputs at H and H-4 must retain their previous values.
    The compiler works leftwards, setting H-1,H-2,H-3 to 011, restoring
    H-4 by the change of prefix masks, then loading the remaining instructions.
    No simulated OR, AND or accumulator output is needed as an argument.
    """
    if s < 1:
        raise ValueError("positive launch delay required")
    _, stream = sample(row, [(t, h+t, 2) for t in range(s)], backend=backend)
    first, second = (state("".join(q[j] for q in stream)) for j in (0, 1))
    prior, other = first, second
    commands = (3, 2, 0) + tuple(q for op in plan for q in COMMANDS[op])
    total = len(commands)+2
    width = s+total
    mask = (1 << width)-1
    chosen = []
    for i in range(1, 2*total+1):
        delta = prefix(first | second, width)
        if i <= 4:
            saved = prefix(prior | other, width)
            bit = row[h-i]
            prior, other = saved ^ (mask if bit else 0), prior
            if i < 4:
                entry = (i != 1) ^ (delta >> s & 1)
            else:
                entry = bit ^ ((delta ^ saved) >> s & 1)
        else:
            phase = (i-1)//2
            target = commands[phase-2] >> (i%2) & 1
            entry = target ^ (delta >> (s+phase) & 1)
        first, second = delta ^ (mask if entry else 0), first
        chosen.append(str(int(entry)))
    return "".join(reversed(chosen))


def sources(deep, backend):
    wave = port.wave
    base = 1228
    release = wave.date(base)
    ref = wave.launch(696, 0, 0, (), backend=backend)
    origin = 2*wave.date(696)-908
    levels, span, wait = (3, 214256, 524288) if deep else (2, 144, 1280)
    p = port.write.wake.clock(levels-1)
    t = release+wait
    positions = [(s, origin-s, span+1) for s in range(t, t+3*p+1)]
    engine, rows = sample(ref, positions, backend=backend)
    taps = port.write.audit(rows, levels)
    phase = port.write.controlled(rows, taps)[0]
    date = release-((-phase) % 4)
    o = 2*release-908
    d = taps[-1]
    initial = date+release+p+d//2+2
    arms = {}
    observations = {}
    for w in range(1 << (levels-1)):
        k = port.index(rows, taps[:-1], w, phase)
        receiver = port.receiver(base, phase, rows[phase+4*k][:d], backend=backend)
        for choice in (0, 1):
            i, j, _, _ = wave.EXAMPLES[base][choice]
            bit = int(i-int(j != 0) != 0)
            arm = port.launch(base, choice, 0, phase, d-1, receiver, backend=backend)
            arms[w, bit] = arm
            if not bit:
                probes = [(s, o-s+d-4, 8) for s in range(initial, initial+3)]
                _, observations[w] = sample(arm, probes, backend=backend)
    for e in (0, 2):
        crops = [int(observations[w][e][0]) for w in range(len(observations))]
        if sum(crops) % 2:
            index = levels-2
            w = next(w for w, q in enumerate(crops) if q and not crops[w ^ (1 << index)])
            words = w, w ^ (1 << index)
            polarity = int(observations[words[1]][e][4])
            return engine, taps, o, date, initial+e, arms, words, polarity
    raise AssertionError("no odd D-4 phase")


def chain(launches, o, d, first, depth, backend):
    """Rerun literal finite patches. There are no changes after tick zero."""
    if depth < 0:
        raise ValueError("negative chain length")
    if not depth:
        return 0
    anchor = o-2*first+d
    probes = [(s, o-s+d-2, 3) for s in range(first, first+depth+1)]
    coverage = [set() for _ in range(depth)]
    count = 0
    for pad in (0, *(1 << j for j in range(depth))):
        right = [0]*(depth+1)
        old = [0]*depth
        change = [0]*depth
        for row in launches:
            for z in range(1 << depth):
                start = anchor-2*depth
                data = "".join(str(row[anchor-i] ^ ((pad >> (i//2-1) if i%2 == 0 else z >> (i//2)) & 1))
                               for i in range(2*depth, 0, -1))
                edited = replace(row, start, data)
                _, samples = sample(edited, probes, backend=backend)
                count += 1
                for j, triple in enumerate(samples):
                    a, b, c = map(int, triple)
                    if z < (1 << j):
                        right[j] ^= c
                    if j < depth:
                        coverage[j].add(triple)
                        if a ^ (b | c) != int(samples[j+1][2]):
                            raise AssertionError("disconnected raw gate")
                        if z < (2 << j):
                            old[j] ^= a
                            change[j] ^= b | c
        if any(old) or not all(change) or not all(right):
            raise AssertionError("full-degree transition failed")
    if any(len(group) != 8 for group in coverage):
        raise AssertionError("a raw input triple was missing")
    return count


def verify(*, deep=False, depth=3, backend="auto"):
    engine, taps, o, date, start, arms, words, polarity = sources(deep, backend)
    d = taps[-1]
    h = o+d-2*start
    total = 5+3*len(PLAN)
    windows = [(date, o-date, d+4)]
    windows += [(s, o-s+d-4, 8) for s in range(start, start+total+1)]
    launches = []
    truths = [""]*(len(PLAN)+1)
    for v, w in enumerate(words):
        patch = compile_patch(arms[w, 0], h, start, PLAN, backend=backend)
        for u in (0, 1):
            bit = polarity ^ u
            row = arms[w, bit]
            arm = replace(row, h-len(patch), patch)
            launches.append(arm)
            _, (baseline, original) = sample(row, windows[:2], backend=backend)
            _, (contact, *history) = sample(arm, windows, backend=backend)
            if contact != baseline or port.bits(contact, taps[:-1]) != w or int(contact[d]) != bit:
                raise AssertionError("damaged contact")
            initial = history[0]
            if initial[0] != original[0] or initial[4:] != original[4:] or initial[1:4] != "110":
                raise AssertionError("damaged operand or register")
            if int(initial[0]) != 1-v or initial[5] != "1":
                raise AssertionError("wrong phase")
            commands = (1, v, 3, 2, 0) + tuple(q for op in PLAN for q in COMMANDS[op])
            for a, b, q in zip(history, history[1:], commands):
                if state(a[2:4]) != q or step(state(a[4:]), q) != state(b[4:]):
                    raise AssertionError("physical command failed")
            y = u & v
            for i in range(len(PLAN)+1):
                if i:
                    y = execute(PLAN[i-1], y)
                block = history[5+3*i][4:]
                if block != "110"+str(y):
                    raise AssertionError("wrong reset or register value")
                truths[i] += block[3]
    count = chain(launches, o, d+3, start+5, depth, backend)
    return Output(engine, taps, words, (words[0] ^ words[1]).bit_length()-1,
                  date, start, tuple(truths), depth+2, count)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="also use the third generated tap")
    parser.add_argument("--depth", type=int, default=3, help="exhaustive fresh-bit turns")
    args = parser.parse_args()
    print(verify(deep=args.deep, depth=args.depth))


if __name__ == "__main__":
    main()
