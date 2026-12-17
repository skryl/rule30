"""Three cyclic tag commands on a permanent 11-tick stationary register."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.heddle_hold.double_relay_bobbin_track_heddle_hold import hold, occurrences
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

PROGRAM = ("01", "1", "01")
PINS = (2, 0, 3)


def decode(window):
    """A single row, sites -5 through 3. No time, input or phase argument."""
    if len(binary(window)) != 9:
        raise ValueError("expected nine cells")
    a, b, c, d = window[5:]
    match window[:5]:
        case "01100":
            return 0, c+d
        case "11010":
            return 1, a if b == "1" else a+b+c
        case "11100":
            return 2, d if d == "1" else d+c+a
    return None


def tick(i):
    return 11*(i//3) + 3*(i % 3)


@dataclass(frozen=True)
class History:
    queues: tuple[str, ...]
    parents: tuple[int, ...]
    column: str
    alarms: tuple[int, ...]


def windows(b, rounds, *, east="", right="0", edit=None, backend="auto"):
    """Edit=(cycle, command within cycle) complements just one head."""
    if b not in (0, 1) or type(rounds) is not int or rounds < 1:
        raise ValueError("expected bit and positive round count")
    change = None
    if edit is not None:
        n, k = edit
        if not (0 <= n < rounds and 0 <= k < 3):
            raise ValueError("head outside the replay")
        change = (tick(3*n+k), PINS[k])
    row = hold(b, east, right)
    probes = [(t, -5, 9) for t in range(11*rounds)]
    _, result = sample(row, probes, backend, flip=change)
    # The native sampler observes before applying the change on its own tick.
    if change:
        t, site = change
        j = site + 5
        w = result[t]
        result[t] = w[:j] + str(1-int(w[j])) + w[j+1:]
    return result


def replay(b, rounds, *, switch=None, **options):
    """Track the writer of every queued symbol with a separate CTS simulation."""
    if switch is not None and b:
        raise ValueError("only a low cycle can be raised")
    edit = None if switch is None else (switch, 0)
    words = windows(b, rounds, edit=edit, **options)
    tape = str(int(b))+"1"
    writers = [-1, -1]
    queues, parents = [], []
    for t, w in enumerate(words):
        state = decode(w)
        if state is None:
            continue
        i = len(queues)
        if switch is not None and i == 3*switch:
            tape = "1" + tape[1:]
        if tick(i) != t or state != (i % 3, tape) or w[5+PINS[i % 3]] != tape[0]:
            raise AssertionError((i, t, tape, state))
        queues.append(tape)
        parents.append(writers.pop(0))
        new = PROGRAM[i % 3] if tape[0] == "1" else ""
        tape = tape[1:] + new
        writers.extend([i]*len(new))
    if len(queues) != 3*rounds:
        raise AssertionError("missed return")
    column = "".join(w[7] for w in words)
    alarms = occurrences(column, "1011")
    start = 0 if b else rounds if switch is None else switch
    if alarms != tuple(range(11*start, 11*rounds, 11)):
        raise AssertionError("extra or missing mark")
    return History(tuple(queues), tuple(parents), column, alarms)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", choices=(0, 1), type=int)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--switch", type=int)
    args = parser.parse_args()
    history = replay(args.bit, args.rounds, switch=args.switch)
    for i, (q, parent) in enumerate(zip(history.queues, history.parents)):
        print(f"{i:4} t={tick(i):5} site={PINS[i%3]} queue={q:3} parent={parent}")
    print("1011 starts", history.alarms)
