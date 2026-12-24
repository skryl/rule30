"""Replay downstream nonlinear mixing of data and the live debit input."""

from argparse import ArgumentParser
from collections import Counter
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port as port
from research.general.orbits.orbits import sample


class Output(NamedTuple):
    backend: str
    taps: tuple
    words: tuple
    offset: int
    date: int
    stride: int
    truth: str


def synthetic(word, p):
    """Drive just the local lemma, independently initializing all four copies."""
    if p < 8 or p % 8 or word < 0 or word >= 1 << p:
        raise ValueError("expected a half-period word of length divisible by eight")
    arms = []
    for i, shift in enumerate((0, p, 4, p+4)):
        state = i*139
        values = []
        for t in range(8*p+80):
            j = (t+shift) % (2*p)
            state = (state & ~1) | ((word >> (j % p) & 1) ^ (j >= p))
            if t >= 6*p+80:
                values.append(state)
            # A at bit 0, NOR resident at bit 1. The next nine
            # positions use the same Rule 30 update in parallel.
            state = (((state << 2) | 2) ^ ((state << 1) | state)) & 2047
        arms.append(values)
    mixed = 0
    for a, b, c, d in zip(*arms):
        mixed |= a ^ b ^ c ^ d
    for k in (3, 7, 12):
        if mixed >> (k-2) & 1:
            return k
    raise AssertionError("no nonlinear response in synthetic sample")


def simulated(rows, taps, phase, *, backend):
    """Load every lower word, with each of the two independent arithmetic inputs."""
    wave = port.wave
    base = 1228
    release = wave.date(base)
    date = release-((-phase) % 4)
    d = taps[-1]
    p = port.write.wake.clock(len(taps)-1)
    prime = date+p+2
    stride = 2048*p
    windows = [(date, 2*release-908-date, d+13)]
    windows += [(s, 2*release-908-s+d, 13) for s in range(prime, prime+3*stride)]
    values = {}
    east = {}
    for w in range(1 << (len(taps)-1)):
        k = port.index(rows, taps[:-1], w, phase)
        receiver = port.receiver(base, phase, rows[phase+4*k][:d], backend=backend)
        for choice in (0, 1):
            i, j, _, _ = wave.EXAMPLES[base][choice]
            b = int(i-int(j != 0) != 0)
            row = port.launch(base, choice, 0, phase, d-1, receiver, backend=backend)
            engine, raw = sample(row, windows, backend=backend)
            contact = raw[0]
            if port.bits(contact, taps[:-1]) != w or int(contact[d]) != b:
                raise AssertionError("wrong loaded vector")
            if contact[d:] != east.setdefault(b, contact[d:]):
                raise AssertionError("word-dependent preload beyond the join")
            values[w, b] = raw[1:]
            for a, z in zip(raw[1:-1], raw[2:]):
                if z[2] == a[0] or int(z[3]) != 1-(int(a[2]) | int(a[3])):
                    raise AssertionError("invalid raw source or NOR")
            for a, z in zip(raw[1+stride:1+2*stride], raw[1+2*stride:]):
                if any(a[i] != z[i] for i in (3, 7, 12)):
                    raise AssertionError("the common recurrence failed")
    return engine, prime, stride, values


def verify(*, deep=False, phase=None, backend="auto"):
    wave = port.wave
    release = wave.date(1228)
    x = wave.launch(696, 0, 0, (), backend=backend)
    o = 2*wave.date(696)-908
    levels, span, wait = (3, 214256, 524288) if deep else (2, 144, 1280)
    t = release+wait
    positions = [(s, o-s, span+1) for s in range(t, t+3*port.write.wake.clock(levels-1)+1)]
    _, rows = sample(x, positions, backend=backend)
    taps = port.write.audit(rows, levels)
    if phase is None:
        phase = port.write.controlled(rows, taps)[0]
    engine, prime, stride, values = simulated(rows, taps, phase, backend=backend)
    for d in (3, 7, 12):
        for w in range(1 << (levels-1)):
            for i in range(levels-1):
                v = w ^ (1 << i)
                if w >= v:
                    continue
                arms = [values[a, b] for a in (w, v) for b in (0, 1)]
                for s in range(stride, 2*stride):
                    truth = "".join(arm[s][d] for arm in arms)
                    if truth.count("1") % 2:
                        return Output(engine, taps, (w, v), d, prime+s, stride, truth)
    raise AssertionError("missing mixed output")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="include the third generated tap")
    parser.add_argument("--synthetic", action="store_true", help="test all eight-bit synthetic sources")
    args = parser.parse_args()
    if args.synthetic:
        print("conditional strip", Counter(synthetic(w, 8) for w in range(256)))
    print(verify(deep=args.deep))


if __name__ == "__main__":
    main()
