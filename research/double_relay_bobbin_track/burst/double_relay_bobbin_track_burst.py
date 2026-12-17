"""Detect runs of phase-four invocations in an ordinary eight-rule program.

The raw replay takes just the literal table and initial bit string. It keeps
one generation as a list of shared appendant strings. Repeated uses of a
string at the same phase share the same expansion and detector summary.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from functools import cache
from typing import NamedTuple

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Builder, advance, chunks, initial
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track


def threshold(layout):
    return 41*layout.B+2


def protect(layout, word, padding=0):
    """Prepend padding unframed copies of P, keeping the same table."""
    if padding < 0:
        raise ValueError("negative padding")
    b = Builder(layout.N)
    return b.join((b.run(padding), word))


class Train(NamedTuple):
    start: int
    length: int


class Observation(NamedTuple):
    commands: int
    first: Train | None
    longest: Train | None
    empty: bool


def predict(layout, word, passes):
    """Independent compressed Track replay. Return a guaranteed train and end."""
    commands = 0
    for _ in range(passes):
        step = advance(layout, word)
        commands += step.commands
        word = step.word
        if not word.blocks:
            k, r = divmod(word.bits, 8)
            if r != 1 or commands % 8:
                raise ValueError("unaligned stop")
            return Train(commands+20*word.bits, 4*k+1), commands+40*word.bits
    return None


def _runs(s):
    """Length of the leading, trailing and longest high runs, plus first index."""
    if not s:
        return 0, 0, 0, 0
    lead = len(s)-len(s.lstrip("1"))
    tail = len(s)-len(s.rstrip("1"))
    longest = max(map(len, s.split("0")))
    return lead, tail, longest, s.find("1"*longest)


def observe(rules, seed, limit, need, lost=(), after=0):
    """Scan consecutive generations for a train. Losses are command indices.

    The optional losses affect the observer alone. Every symbol still
    contributes to phase advancement and the original appendant decisions.
    The optional after cutoff tests late suffixes of a trace.
    The first returned train has exactly need hits. Longest counts the
    maximum number of observed consecutive hits over all generations.
    """
    if len(rules) != 8 or need <= 0 or limit < 0:
        raise ValueError("need eight phases, positive threshold and nonnegative limit")
    lost = sorted(set(lost))

    @cache
    def dispatch(phase, piece):
        hits = piece[(4-phase) % 8::8]
        lead, tail, longest, start = _runs(hits)
        children = tuple(rules[(phase+i) % 8] for i, b in enumerate(piece)
                         if b == "1" and rules[(phase+i) % 8])
        first = hits.find("1"*need) if longest >= need else -1
        return children, (len(hits), lead, tail, longest, start, first)

    t = run = 0
    first = longest = None
    parts = [seed] if seed else []
    for _ in range(limit):
        if not parts:
            break
        following = []
        for piece in parts:
            q = t % 8
            base = t+(4-q) % 8
            children, status = dispatch(q, piece)
            following.extend(children)
            lo = bisect_left(lost, t)
            hi = bisect_left(lost, t+len(piece))
            if t+len(piece) <= after:
                status = (0,)*6
            elif hi != lo or t < after:
                hits = list(piece[(4-q) % 8::8])
                for i in range((after-base+7)//8):
                    hits[i] = "0"
                for u in lost[lo:hi]:
                    if u % 8 == 4:
                        hits[(u-base)//8] = "0"
                s = "".join(hits)
                lead, tail, width, start = _runs(s)
                status = len(s), lead, tail, width, start, s.find("1"*need) if width >= need else -1
            size, lead, tail, width, start, hit = status
            if size:
                left = Train(base-8*run, run+lead)
                here = Train(base+8*start, width)
                for candidate in (left, here):
                    if candidate.length and (longest is None or candidate.length > longest.length):
                        longest = candidate
                if first is None:
                    if left.length >= need:
                        first = Train(left.start, need)
                    elif hit >= 0:
                        first = Train(base+8*hit, need)
                run = run+size if size == lead else tail
            t += len(piece)
        parts = following
    dispatch.cache_clear()
    return Observation(t, first, longest, not parts)


def example(padding=0, misses=0, late=False):
    """Materialize the smallest halting alphabet. Miss the last hit in
    each of the first several disjoint windows of the predicted train.
    """
    if misses < 0:
        raise ValueError("negative loss count")
    layout = Layout([Row("halt", False, (), ())])
    p = layout.literal()
    word = protect(layout, initial(layout, (0,)), padding)
    seed = encode("".join(chunks(word, p)))
    train, end = predict(layout, word, 1)
    width = threshold(layout)
    lost = [train.start+8*((i+1)*width-1) for i in range(misses)]
    result = observe(track(p).program.rules, seed, 100, width, lost, train.start if late else 0)
    if not result.empty or result.commands != end:
        raise AssertionError("did not reach the predicted end")
    if (misses+1)*width <= train.length and result.first is None:
        raise AssertionError("a protected train was lost")
    return layout.B, width, train, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--padding", type=int, default=0)
    parser.add_argument("--misses", type=int, default=0)
    parser.add_argument("--late", action="store_true", help="test the guaranteed suffix only")
    args = parser.parse_args()
    b, threshold_value, prediction, replay = example(args.padding, args.misses, args.late)
    print("B", b, "threshold", threshold_value)
    print("predicted", prediction)
    print("measured", replay)
