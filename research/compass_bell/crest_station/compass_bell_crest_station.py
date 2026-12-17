"""A stationary detector on two inputs of the three-phase Crest example.

Always watch sites 0 and 1 for 01. The five moving cells and the source
trace are independent cross-checks. They never steer the detector.
With --diagnostic, also replay four separate one-cell interventions.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest.compass_bell_crest import TRI
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.pilot.watch_head_pilot import BASE
from research.watch.program.watch_program import STABLE, WALL

PATCH = {"1": 0x15689DA6ABF1DE4, "10": 0x15609DA6ABF1DE4}
STRIPE = 0x54CF259FB5DC7F382511A0731F6EAC276848
SITES = {"lower": 444, "mark": 450, "head": 458}
STOP = 4000
OPEN = 396


def age(p, j, word):
    """Odd pilot time for the shorter Bell code, including its empty case."""
    if j < 0:
        raise ValueError("negative command")
    val, last = 1, None
    for i in reversed(range(len(binary(word)))):
        color = 9 if word[i] == "0" else 13 if p.armed(j+i) else 10
        fee = 16-color if last is None else (16*last-color-1) % 13+1
        val, last = 16*val-fee, color
    return 2*16**j*val+1


def board(word):
    if word not in PATCH:
        raise ValueError("the station covers the two tapes 1 and 10")
    return Row(f"{PATCH[word]:058b}"[::-1], 1, "".join(map(str, WALL)),
               f"{STRIPE:0143b}"[::-1])


def beat(j):
    """One bounded cadence for both rows, used only for state comparison."""
    if j < 0:
        raise ValueError("negative command")
    if j < 2:
        return OPEN*j
    return 416+104*(j-2)+(56, 48, 24)[(j-2) % 3]


def decode(bits):
    low, flag, side, tag, head = (bits[k] == "1" for k in (0, 6, 10, 13, 14))
    if flag:
        return 1, "01" if low else "1"
    if low and tag:
        return 2, ""
    if not head:
        return 1, "01"
    if side:
        return 2, "1"
    return 0, "1" if low else "10"


@dataclass(frozen=True)
class Run:
    backend: str
    tape: str
    change: str | None
    lower_mark_head: str
    states_checked: int
    signals: tuple
    first: int | None
    stable: int | None


def replay(word, change=None, backend="auto"):
    """Read the full orbit. A diagnostic flip occurs after sampling tick 396."""
    if change is not None and (change not in SITES or (word == "10" and change != "lower")):
        raise ValueError("unknown intervention")
    start = board(word)
    flip = None if change is None else (OPEN, SITES[change])
    end = STOP if flip is None else OPEN
    windows = [(t, 0, 14) for t in range(STOP+1)]
    windows.extend((t, 48+t, 154) for t in range(end+1))
    windows.sort()
    mode, raw = sample(start, windows, backend, flip=flip)
    fixed, moving = [], []
    for (_, site, _), row in zip(windows, raw, strict=True):
        (moving if site else fixed).append(row)
    first = next((t for t, row in enumerate(fixed) if row[:2] == "01"), None)
    stable = next((t for t in range(0, STOP+1, 10)
                   if (first is None or t < first) and
                   int(fixed[t][1:14][::-1], 2) in STABLE), None)
    if (first is None) == (stable is None):
        raise AssertionError("no unique verdict in the replay")

    # Compare the complete mounted pilot strip with a separate Rule 30 cone.
    origin = age(TRI, 0, word)
    _, upper = sample(BASE, [(t, t-4, 154) for t in range(origin, origin+end+1)], backend)
    if moving != upper:
        raise AssertionError("moving half-line changed")
    pulses = [t for t in range(0, OPEN, 2) if moving[t][6] == "1"]
    if pulses != list(range(6, OPEN, 26)) or moving[292] != moving[OPEN]:
        raise AssertionError("wrong raw recurrences")
    contact = "".join(moving[OPEN][i] for i in (0, 6, 14))

    # Cross-check only after collecting the trajectory and the detector result.
    source = TRI.program.states(word, end)
    signals = []
    j, state = 0, None
    while (t := beat(j)) <= end:
        state = next(source, state)
        bits = moving[t]
        signal = bits[0] == "0" and bits[6] == bits[14] == "1"
        if decode(bits) != state or signal != (state[0] == TRI.mark and state[1].startswith("1")):
            raise AssertionError(("wrong CTS readout", j, state))
        if signal:
            signals.append(t)
        j += 1
    return Run(mode, word, change, contact, j, tuple(signals), first, stable)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for tape in PATCH:
        print(replay(tape, backend=args.backend))
        if args.diagnostic:
            for site in (SITES if tape == "1" else ("lower",)):
                print(replay(tape, site, args.backend))
