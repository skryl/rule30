"""A finite sequence of causal links, checking each link in isolation."""

import argparse
from pathlib import Path
import re

from research.general.grid_revisit import grid_revisit as gr


def certificate():
    """Recover the shared suffix from the Lean certificate, then check every cell."""
    path = Path(__file__).resolve().parents[3] / "Rule30" / "GridRevisitLoop.lean"
    base = int(re.search(r"def base : Nat := (0x[0-9a-f]+)", path.read_text())[1], 16)
    extra = "".join(str((base >> (j + 1414) & 1) ^ int(j % 7 == 0))
                    for j in range(-125, -1415, -1))
    for record, word in ((gr.ACTIVE, base), (gr.HELD, base ^ (1 << 1338))):
        row = gr.initial(record, extra)
        if sum(row(i) << (i + 1414) for i in range(-1414, 1417)) != word:
            raise AssertionError("the physical installation disagrees with the witness")
    return gr.Trial(gr.ACTIVE, gr.HELD, extra, gr.DEMO, 23)


def verify(trial):
    """All decisions in each unedited run, plus isolated output flips."""
    gr.replay(trial)
    dates = trial.dates()
    delay = trial.spacing - 2
    writes = {t + 2 for t in dates[:-1]}
    count = 0
    for data in (trial.active, trial.held):
        src = gr.initial(data, trial.suffix)
        m = trial.spacing + 4
        for t, row in enumerate(gr.wire.run(src, dates[-1], -m, m)):
            if t not in writes:
                continue
            x = row.advance(delay)
            y = row.flip(1).advance(delay)
            if x.read(2, 4) != y.read(2, 4) or x[3] == y[3] or x.advance(2)[1] == y.advance(2)[1]:
                raise AssertionError(("failed link", t))
            count += 1
    return count


def extend(pair, probes, cut, t, want, mask, spacing):
    """Add a shared group of initial bits without changing earlier responses.

    The first two traces are natural. Each diagnostic ray starts with
    the natural bit at the previous write, then uses the diagnostic
    eastern pair. The causal test takes place only in these two copies.
    """
    delta = spacing - 2
    start = t - delta
    local = (1 << (delta + 1)) - 1
    width = cut - (3 - t)

    def advance(pair, probes, raw):
        x, y = pair
        x, y = gr.advance(x, raw, mask), gr.advance(y, raw, mask)
        if probes is not None:
            u, v = probes
            probes = (gr.advance(u, x[0] >> start & 1, local),
                      gr.advance(v, y[0] >> start & 1, local))
        return (x, y), probes

    def match(pair, probes):
        # The first run forces the final five digits, so only test the others.
        code = ""
        for j, a in zip(range(3, -2, -1), (1, 0, want, want, want)):
            b = 0 if j == 3 else a
            raw = (gr.advance(pair[0], 0, mask)[0] >> t & 1) ^ a
            pair, probes = advance(pair, probes, raw)
            if pair[1][0] >> t & 1 != b:
                return None
            if probes is not None and (probes[0][0] >> delta & 1 != b or
                                       probes[1][0] >> delta & 1 != a):
                return None
            code += str(raw ^ int((j - t) % 7 == 0))
        return pair, code

    def visit(pair, probes, i):
        if i == width:
            return match(pair, probes)
        for bit in (0, 1):
            raw = bit ^ int((cut - i) % 7 == 0)
            result = visit(*advance(pair, probes, raw), i + 1)
            if result is not None:
                updated, code = result
                return updated, str(bit) + code
        return None

    result = visit(pair, probes, 0)
    if result is None:
        raise LookupError(f"no direct link at tick {t} for this prefix")
    return result


def reconstruct(word=gr.DEMO, spacing=23):
    if not word or not 5 <= spacing <= 24:
        raise ValueError("supply a nonempty program and spacing from 5 to 24")
    gr.wire.binary(word)
    dates = gr.Trial(gr.ACTIVE, gr.HELD, "", word, spacing).dates()
    mask = (1 << (dates[-1] + 1)) - 1
    cut = -75 - 2 * len(gr.ACTIVE)
    pair = tuple(gr.rays(gr.initial(data, ""), cut, dates[-1]) for data in (gr.ACTIVE, gr.HELD))
    suffix = ""
    for i, (t, bit) in enumerate(zip(dates, word)):
        probes = None
        if i:
            start = dates[i - 1] + 2
            local = (1 << (spacing - 1)) - 1
            # The previous write lies on the ray immediately east of the cut.
            probes = tuple(((a >> start & local) ^ local, b >> start & local) for a, b in pair)
        pair, more = extend(pair, probes, cut, t, 1 - int(bit), mask, spacing)
        suffix += more
        cut -= len(more)
    return gr.Trial(gr.ACTIVE, gr.HELD, suffix, word, spacing)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="reconstruct the suffix from scratch")
    args = parser.parse_args()
    trial = certificate()
    if args.search and trial != reconstruct():
        raise AssertionError("search and certificate differ")
    print(f"{verify(trial)} causal links across the two runs")


if __name__ == "__main__":
    main()
