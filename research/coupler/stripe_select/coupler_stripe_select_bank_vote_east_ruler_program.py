"""Exhaust short stored timing programs and measure all recurring counter words on each chain."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import encode
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_cadence import scan
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler import (
    code, first, rank,
)
from research.general.orbits.orbits import suffix


@dataclass(frozen=True)
class Trial:
    program: str
    literal: str
    levels: tuple
    answer_ref: str
    timing_ref: str
    words: tuple
    flags: tuple
    last: int


def chain(group, width, start, last):
    """Execute all intervening CNOTs, testing each actual handoff and wait."""
    def bit(t, i):
        if not (0 <= t < len(group) and -width <= i <= start+2):
            raise AssertionError("increase the sampled window")
        return int(group[t][width+i])

    if (bit(0, start+1), bit(0, start+2)) != (0, 1) or bit(0, start) == bit(1, start):
        raise AssertionError("missing initial launch")
    dates, answers = [0], [bit(0, start)]
    t = 0
    for i in range(start, last, -1):
        neighbor = bit(t, i-1)
        while bit(t, i+1):
            t += 1
        t += 1
        if bit(t, i-1) != neighbor ^ answers[-1]:
            raise AssertionError("failed CNOT")
        dates.append(t)
        answers.append(bit(t, i-1))
    flags = [int(b == a+1) for a, b in zip(dates[1:], dates[2:])]
    return "".join(map(str, answers)), "".join(map(str, flags)), dates


def run(literal, n, spacing, backend, width=80, horizon=224):
    base = encode(literal+"0")
    start = len(literal)+31
    ticks = [m*spacing for m in range((2 << n)+1)]
    windows = [(t+i, t+i-width, width+len(base.data)) for t in ticks for i in range(horizon)]
    engine, frames = suffix(base, windows, backend)
    groups = [frames[i:i+horizon] for i in range(0, len(frames), horizon)]
    if any(g[0][width-14:] != "0"*14+base.data for g in groups):
        raise ValueError("spacing is not a common return of the program and fixture")
    targets = [scan(t, g, width, 0) for t, g in zip(ticks[1:], groups[1:])]
    levels = tuple(targets[(1 << i)-1].marker for i in range(n+2))
    if any(a >= b for a, b in zip(levels, levels[1:])):
        raise AssertionError("marker order")
    reads = [chain(g, width, start, -levels[n]-2) for g in groups[:-1]]
    program = reads[0][1][:len(literal)]
    for answers, waits, dates in reads:
        if (waits[:len(literal)] != program or dates[-1] >= spacing
                or dates[:len(literal)+3] != reads[0][2][:len(literal)+3]
                or answers[:len(literal)] != reads[0][0][:len(literal)]):
            raise AssertionError("program did not return or deadline missed")
    indexes = [start+depth for depth in levels[:n]]
    words = tuple("".join(a[i] for i in indexes) for a, _, _ in reads)
    flags = tuple("".join(f[i] for i in indexes) for _, f, _ in reads)
    refs = code(words, n), code(flags, n)
    for m, target in enumerate(targets):
        k = rank(m+1)
        if target.marker != levels[k]:
            raise AssertionError("receiver at unexpected marker")
        for word, ref in zip((words[m], flags[m]), refs):
            if first(word, ref) != min(n, k):
                raise AssertionError("wrong address")
            for i in range(min(k+1, n)):
                if int(target.frame[levels[i]-1]) != int(word[i] != ref[i]):
                    raise AssertionError("wrong marker polarity")
    return engine, Trial(program, literal[::-1], levels, *refs, words, flags,
                         max(d[-1] for _, _, d in reads))


def replay(bits=2, width=3, spacing=1 << 22, backend="auto"):
    if bits < 1 or width < 1 or spacing < 224 or spacing % 32:
        raise ValueError("use positive widths and a common clock multiple of 32")
    rows = []
    for x in range(1 << bits):
        engine, trial = run(format(x, f"0{bits}b"), width, spacing, backend)
        for old in rows:
            if first(old.literal, trial.literal) != first(old.program, trial.program):
                raise AssertionError("program and literal prefix lengths disagree")
        rows.append(trial)
    if len({(trial.program, flags) for trial in rows for flags in trial.flags}) != 1 << (bits+width):
        raise AssertionError("program and live controls not independently realized")
    return engine, sorted(rows, key=lambda trial: trial.program)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=2)
    parser.add_argument("--width", type=int, default=3)
    parser.add_argument("--spacing", type=int, default=1 << 22)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, rows = replay(args.bits, args.width, args.spacing, args.backend)
    print(engine, len(rows), "programs through", args.spacing*(2 << args.width))
    for row in rows:
        print(row.program, row.literal, row.levels, row.answer_ref, row.timing_ref,
              len(set(row.words)), len(set(row.flags)), row.last)


if __name__ == "__main__":
    main()
