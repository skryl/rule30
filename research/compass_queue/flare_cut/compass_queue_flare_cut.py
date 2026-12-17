"""Two stationary alarms and a one-cell intervention on the Relay family.

Watch 1100 at sites 7..10 and 0011 at sites -2..1 on every tick.
Each optional intervention starts a separate copy of the unedited orbit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_relay import compass_bell_crest_relay as relay
from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def stretch(word):
    """Insert only ordinary 101 blocks, with no decision about the source."""
    if len(binary(word)) < 3:
        return word
    return word[:3] + "".join("101"+word[j:j+3] for j in range(3, len(word)+1, 3))


def board(word):
    return relay.board(stretch(word))


def slot(n, i):
    """Location of independent input bit i in a tape with n blocks."""
    if not 0 <= i <= n or n < 1:
        raise ValueError("expected n >= 1 and 0 <= i <= n")
    return relay.anchor(2*(n+i))+12+(i > 0)


def trial(k):
    return 24+572*k


def first(rows):
    direct = next((t for t, s in enumerate(rows) if s[9:13] == "1100"), None)
    later = next((t for t, s in enumerate(rows) if s[:4] == "0011"), None)
    return direct, later


def shield(word):
    """Check the invariant from elapsed tick 9, assuming the proved western wall.

    The integer state holds cells 6..14. Both possible higher bits enter the
    search. The phase shift by 39 advances the period-143 background a tick.
    """
    if len(binary(word)) != 9:
        raise ValueError("expected nine bits packed from low to high")
    todo = [(9, int(word[::-1], 2))]
    seen = set()
    while todo:
        t, v = todo.pop()
        if (t, v) in seen:
            continue
        seen.add((t, v))
        left = int(bit(43+39*t))
        if not left and (v & 1) != int(bit(44+39*t)):
            raise AssertionError("escape through the western boundary")
        if v >> 1 & 15 == 3:
            raise AssertionError("1100 at a reachable shield state")
        for u in (v, v+512):
            nxt = ((u << 1 | left) ^ (u | u >> 1)) & 511
            todo.append(((t+1) % 11, nxt))
    return len(seen)


@dataclass(frozen=True)
class Intervention:
    tick: int
    pin_before: int
    direct: int | None
    later: int | None
    shield_states: int | None


@dataclass(frozen=True)
class Result:
    backend: str
    tape: str
    patch: int
    trials: int
    first_mark: int | None
    direct: int | None
    later: int | None
    through: int
    edits: tuple[Intervention, ...]


def replay(word, diagnostic=False, backend="auto", extra=1):
    if not relay.family(word) or extra < 0:
        raise ValueError("expected (b01)+ c and nonnegative extra trial count")
    n = len(word)//3
    x = board(word)
    through = trial(2*n+extra)+16
    windows = [(t, -2, 17) for t in range(through+1)]
    mode, rows = sample(x, windows, backend)
    direct, later = first(rows)

    # Only now compare those two free-running records with the source.
    pins, written, mark = [], "", None
    for j, (phase, queue) in enumerate(relay.TABLE.states(word, 3*(2*n+extra)+1)):
        if not queue or queue != (word+written)[j:]:
            raise AssertionError(("source accounting", j))
        if phase == 1:
            t = trial(j//3)
            pin = int(rows[t][12])
            if rows[t-1][12] != "0" or rows[t][9:12] != "110" or str(pin) == queue[0]:
                raise AssertionError(("control bit", j, t))
            pins.append((t, pin))
            if queue[0] == "1":
                if j < len(word) or written[j-len(word)] != "1":
                    raise AssertionError("mark did not use a written symbol")
                mark = j
                break
        if queue[0] == "1":
            written += relay.TABLE.rules[phase]
    expected = ((None, None) if mark is None else (trial(mark//3), trial(mark//3)+16))
    if (direct, later) != expected:
        raise AssertionError(("alarm dates", direct, later, expected))

    edits = []
    if diagnostic:
        for t, pin in pins:
            # sample applies the edit *after* emitting that time slice. Include
            # the edited row itself when checking the immediate detector.
            _, altered = sample(x, windows, backend, flip=(t, 10))
            if altered[:t+1] != rows[:t+1]:
                raise AssertionError("intervention affected its past")
            altered[t] = altered[t][:12]+str(1-pin)+altered[t][13:]
            pair = first(altered)
            if pair != ((t, t+16) if pin else (None, None)):
                raise AssertionError(("edited alarms", t, pin, pair))
            states = None if pin else shield(altered[t+7][8:17])
            edits.append(Intervention(t, pin, *pair, states))
    return Result(mode, word, len(x.data), len(pins), mark, direct, later, through, tuple(edits))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", default="0111")
    parser.add_argument("--last", default="0")
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", type=int, metavar="N", help="all words with 1..N blocks")
    args = parser.parse_args()
    if args.all is None:
        print(replay(relay.tape(args.blocks, args.last), args.diagnostic, args.backend))
    else:
        for n in range(1, args.all+1):
            runs = [replay(w, args.diagnostic, args.backend) for w in relay.words(n)]
            dates = sorted({r.direct for r in runs if r.direct is not None})
            print(n, "blocks", len(runs), "tapes", "dates", dates,
                  "quiet", sum(r.direct is None for r in runs),
                  "edits", sum(len(r.edits) for r in runs))
