"""An all-tape experiment with the immediate 1100 alarm and one-cell veto."""

from argparse import ArgumentParser

from research.compass_bell.crest_ribbon import compass_bell_crest_ribbon as ribbon
from research.compass_queue.flare_cut.compass_queue_flare_cut import Intervention, Result, first, shield
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


def board(word):
    """Preserve the original operands, adding independent copies in each period."""
    x = ribbon.board(word)
    data = list(x.data)
    for k, (b, c) in enumerate(ribbon.layout(word)):
        j = ribbon.anchor(k)-x.start
        data[j+17] = c
        if k % 2:
            data[j+14:j+17] = [c, c, str(1-int(b))]
    return Row("".join(data), x.start, x.left, x.right)


def trial(k):
    return 24+286*k


def replay(word, diagnostic=False, backend="auto", extra=1):
    x = board(word)
    if extra < 0:
        raise ValueError("negative extra trials")
    count = len(word)+2+extra
    through = trial(count-1)+16
    windows = [(t, -2, 17) for t in range(through+1)]
    mode, rows = sample(x, windows, backend)
    direct, later = first(rows)
    mark, heads = ribbon.source(word, count)
    expected = (None, None) if mark is None else (trial(mark//3), trial(mark//3)+16)
    if (direct, later) != expected:
        raise AssertionError(("alarm dates", word, direct, later, expected))

    edits = []
    for k, head in enumerate(heads):
        t = trial(k)
        pin = 1-int(head)
        if rows[t-1][12] != "0" or rows[t][9:13] != "110"+str(pin):
            raise AssertionError(("control bit", word, k, rows[t][9:13], head))
        if not diagnostic:
            continue
        _, changed = sample(x, windows, backend, flip=(t, 10))
        if changed[:t+1] != rows[:t+1]:
            raise AssertionError("intervention affected its past")
        # sample returns the pre-edit observation on the altered tick.
        changed[t] = changed[t][:12]+head+changed[t][13:]
        pair = first(changed)
        if pair != ((t, t+16) if pin else (None, None)):
            raise AssertionError(("edited alarms", word, k, pin, pair))
        states = None if pin else shield(changed[t+7][8:17])
        edits.append(Intervention(t, pin, *pair, states))
    return Result(mode, word, len(x.data), len(heads), mark, direct, later, through, tuple(edits))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="10")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--all", type=int, metavar="N", help="all tapes of length up to N")
    args = parser.parse_args()
    if args.all is None:
        print(replay(args.tape, args.diagnostic, args.backend))
    else:
        total = quiet = generated = edits = 0
        for tape in words(args.all):
            r = replay(tape, args.diagnostic, args.backend)
            total += 1
            edits += len(r.edits)
            if r.first_mark is None:
                quiet += 1
            elif r.first_mark >= len(tape):
                generated += 1
        print(total, "tapes", quiet, "quiet prefixes", generated, "generated marks", edits, "edits")
