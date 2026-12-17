"""Replay the 20-tick station feeding the Harbor receiver.

The first 0101000 is a marker for leaving this station. Both final
answers at site 1 can follow it.
"""

from typing import NamedTuple

from research.copper_guard.harbor_twin.copper_guard_harbor_twin import LINK, TRANSFER, initial
from research.general.orbits.orbits import first, sample

CORE = 0x3341F35FB173
GUIDE = f"{0xFF32E:020b}"[::-1]
HOLD = {2, 6, 10, 26, 38, 42, 58}
LOSS = {1, 25, 33, 34, 57}
MARKS = ("11100", "10101", "01000")
WORD = "0101000"


def lag(q):
    """First deviation from GUIDE, or None for a returning trial."""
    if not 0 <= q < 64:
        raise ValueError("expected a six-bit operand")
    if q in HOLD:
        return None
    if q % 2:
        return 1
    if q in (8, 16, 24, 40, 48, 56):
        return 5
    if q in (14, 22, 30, 46, 54, 62):
        return 7
    return 8


class Exit(NamedTuple):
    backend: str
    contacts: tuple
    first47: int
    first44: int


def replay(b, *, flip=False, backend="auto"):
    """Use absolute dates even on the two diagnostic continuations."""
    x = initial(b)
    edit = (TRANSFER, LINK) if flip else None
    end = 19000
    trials = [(t, 1, 53) for t in range(0, end, 20)]
    used, values = sample(x, trials, backend, flip=edit)
    contacts = []
    for k, bits in enumerate(values):
        if int(bits[:47][::-1], 2) != CORE:
            raise AssertionError(("failed restoration", k))
        q = int(bits[47:][::-1], 2)
        if q not in HOLD | LOSS or (contacts and contacts[-1] == 42 and q not in HOLD):
            raise AssertionError(("unexpected successor", k, q))
        contacts.append(q)
        if q not in HOLD:
            break
    else:
        raise AssertionError("no exit in comparison interval")

    def measure(i, word):
        return first(x, word, end, backend, site=i, vertical=True, flip=edit)[1]

    a = min(t for t in (measure(47, word) for word in MARKS) if t is not None)
    c = measure(44, WORD)
    if (a, c) != (20*k + lag(q), 20*k + (20 if q == 34 else 8)):
        raise AssertionError(("wrong marker time", k, q, a, c))
    return Exit(used, tuple(contacts), a, c)


if __name__ == "__main__":
    for edited in (False, True):
        for bit in (0, 1):
            r = replay(bit, flip=edited)
            mode = "diagnostic" if edited else "ordinary"
            print(f"{r.backend} {mode} B={bit}, C={bit ^ int(edited)}, "
                  f"{len(r.contacts)-1} returns, loss on {r.contacts[-1]}, "
                  f"first at 47 and 44: {r.first47}, {r.first44}")
