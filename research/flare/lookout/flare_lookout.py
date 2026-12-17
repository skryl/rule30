"""Three-state receiver with an open eastern input in a period-143 field."""

from argparse import ArgumentParser

from research.compass_queue.flare.compass_queue_flare import bit
from research.flare.intercept.flare_intercept import clocks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

STATES = (6, 10, 14)
WEST = "".join(bit(144-j) for j in range(143))


def board(word, right="0"):
    if word < 0 or word % 16 not in STATES:
        raise ValueError("the first four cells must encode 6, 10 or 14")
    return Row(f"{word:b}"[::-1], 107, WEST, right)


def replay(word, rounds, backend="auto", right="0"):
    if rounds < 0:
        raise ValueError("negative observation count")
    row = board(word, right)
    engine, cells = sample(row, [(11*i, 107, 4) for i in range(rounds+1)], backend)
    history = []
    hit = None
    for i, v in enumerate(cells):
        state = int(v[::-1], 2)
        if state % 2:
            hit = 11*i
            break
        if state not in STATES:
            raise AssertionError("no matching return state")
        history.append(state)
    through = 11*rounds if hit is None else hit+205
    found = clocks(row, through, backend)
    expected = (None, None) if hit is None else (hit+204, hit+205)
    if found != expected:
        raise AssertionError((found, expected))
    return engine, history, hit, found


def choose(state, operands):
    """At sites 111,112,113 read u,v,w in the low three bits."""
    if state not in STATES:
        raise ValueError("receiver is not ready")
    u = bool(operands & 1)
    if state == 6:
        return u
    if state == 10:
        return False
    return not (u and operands & 6)


def masks(active, width=11):
    """Propagate both possible extensions at every tick."""
    if not 11 <= width <= 13:
        raise ValueError("use a band of 11 to 13 bits")
    words = {12+(s << 4)+(d << 8) for s in STATES for d in range(1 << (width-8))
             if choose(s, d) == active}
    out = []
    for t in range(12):
        out.append(sum(1 << w for w in words))
        left = int(bit(140+39*t))
        if not left and any((w & 1) != int(bit(141+39*t)) for w in words):
            raise AssertionError("unprotected exterior")
        if t < 11:
            words = {(((w << 1) | left) ^ (w | (w >> 1) | (b << (width-1)))) & ((1 << width)-1)
                     for w in words for b in (0, 1)}
    if any(bool(w & 16) != active for w in words):
        raise AssertionError("ambiguous gate output")
    return out


def diagnostic(word, rounds, backend="auto", right="0"):
    """Compare the unmodified contacts to a copy changed at the final gate."""
    _, history, hit, _ = replay(word, rounds, backend, right)
    if hit is None:
        raise ValueError("no release during this sample")
    row = board(word, right)
    windows = [(11*j, 107, 7) for j in range(len(history))]
    _, samples = sample(row, windows, backend)
    for j, (state, data) in enumerate(zip(history, samples)):
        if choose(state, int(data[4:][::-1], 2)) != (j == len(history)-1):
            raise AssertionError("incorrect gate prediction")
    contact = hit-11, (109 if history[-1] == 14 else 111)
    _, (back,) = sample(row, [(hit, 107, 4)], backend, flip=contact)
    if int(back[::-1], 2) not in STATES:
        raise AssertionError("failed to rearm")
    pair, signal = clocks(row, hit+204+250, backend, flip=contact)
    if (pair is not None and pair < hit+215) or (signal is not None and signal < hit+216):
        raise AssertionError("report not suppressed")
    return contact, pair, signal


def direct(word, ticks, backend="auto", right="0"):
    """First completed 1001 at 108, searching every start from zero."""
    row = board(word, right)
    _, bits = sample(row, [(t, 108, 1) for t in range(ticks+1)], backend)
    start = "".join(bits).find("1001")
    return None if start < 0 else start+3


def motion():
    """Count all partial seeds giving an unchanged prefix one round later."""
    def same(v):
        center = (v >> 11) & 1
        for _ in range(11):
            v ^= v >> 1 | v >> 2
        return v & 1 == center

    west = sum(int(bit(i+38)) << (i-96) for i in range(96, 107))
    paths = [west | (s << 11) | (j << 15) for s in STATES for j in range(128)]
    lengths = []
    for _ in range(39):
        paths = [v >> 1 for u in paths for v in (u, u | (1 << 22)) if same(v)]
        lengths.append(len(paths))
    return lengths


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", type=lambda x: int(x, 0), nargs="?", default=6)
    parser.add_argument("--rounds", type=int, default=250)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, args.rounds, args.backend))
