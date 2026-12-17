"""Retain the complete candidate Track word through a physical rank selection."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode as letters, track
from research.moving_reel.ballot.moving_reel_ballot import encode, stream
from research.general.orbits.orbits import first, sample


def deck(register, site):
    """Copy literal cells for every enabled digit, including all later digits."""
    slots = stream(register, site)
    return "".join(b if b == "." else b + register[::2 << i] + "."
                   for i, b in enumerate(slots))


def source(register, pattern):
    """Independent literal eight-rule run to its first true-half sweep."""
    if not register:
        raise ValueError("need a nonempty launch")
    machine = track(pattern)
    phase, data, k = 0, register, 0
    while not phase:
        phase, data = machine.replay(phase, data)
        k += 1
    code = letters(data)
    contacts = []
    for j, (p, tape) in enumerate(machine.program.states(code, len(code), 4)):
        if j % 8 == 1:
            if p != 5:
                raise AssertionError((p, j))
            contacts.append(tape[0])
    if "".join(contacts) != data:
        raise AssertionError((contacts, data))
    return k, data


@dataclass(frozen=True)
class Result:
    backend: str
    slots: int
    first: int | None
    delivery: int
    live_word: str | None
    diagnostic_word: str | None


def replay(register, site, pattern="01101", backend="auto", *, full=False, diagnose=False):
    slots = deck(register, site)
    row = encode(slots, full=full)
    stop = 143*len(slots)+163
    name, hit = first(row, "0011", stop, backend, site=-2)
    # Only after running the detector do we use the source to check the handoff.
    k, expected = source(register, pattern)
    arrival = 143*(k-1)+132
    _, value = sample(row, [(arrival, 5, 1), (arrival, 3, 1)], backend)
    winner = expected[site] if site < len(expected) else "0"
    if value != ["1", winner] or hit != (arrival+31 if winner == "0" else None):
        raise AssertionError((value, winner, hit, k))
    flip = None
    if winner == "0":
        if not diagnose:
            return Result(name, len(slots), hit, 143*k, None, None)
        flip = (arrival, 9)
        if first(row, "0011", stop, backend, site=-2, flip=flip)[1] is not None:
            raise AssertionError("diagnostic edit did not block the alarm")
    windows = [(143*i+d, j, 1) for i in range(k, k+len(expected)+1)
               for d, j in ((0, 9), (132, 5), (132, 3))]
    _, pins = sample(row, windows, backend, flip=flip)
    recovered = "".join(pins[2:-1:3])
    if set(pins[::3]) != {"1"} or "".join(pins[1::3]) != "1"*len(expected)+"0" or recovered != expected:
        raise AssertionError((recovered, expected, pins))
    return Result(name, len(slots), hit, 143*k,
                  recovered if flip is None else None, recovered if flip else None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("register")
    parser.add_argument("site", type=int)
    parser.add_argument("--pattern", default="01101")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--diagnose", action="store_true")
    args = parser.parse_args()
    print(replay(args.register, args.site, args.pattern, args.backend,
                 full=args.full, diagnose=args.diagnose))
