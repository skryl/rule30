"""One generated high chooses whether X goes behind Y at a Bobbin return."""

from argparse import ArgumentParser

from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.general.orbits.orbits import sample
from research.tag_relay_apex.braid.tag_relay_apex_braid import (
    LABELS, MESSAGES, OPENING, SPINS, board, dictionary, message, period, tick, word,
)


def replay(start, site=None, backend="auto"):
    """Read the ordinary trajectory or compare one intervention at 174 or 179.

    The short route begins at X. The long route begins at 01100
    and waits for the actual YY at command 20.
    """
    if start not in ("10", "11") or site not in (None, 174, 179):
        raise ValueError("start at 10 or 11 and optionally clear 174 or 179")
    if start == "10" and site == 174:
        raise ValueError("the short route has a low head at 174")
    first = 20 if start == "11" else 0
    row = board(start, first+6, backend=backend)
    t, windows = OPENING, []
    change = None
    for n in range(first+6):
        dt, j = message(n)
        windows.append((t+dt, j, 38))
        if n == first+2 and site is not None:
            change = t+dt, site
        t += period(SPINS[n % 5])
    _, data = sample(row, windows, backend, flip=change)
    tape, words = "0"+start+"00", []
    for n, bits in enumerate(data):
        k = n % 5
        value = dictionary(k)[bits[:8]]
        if value != tape or bits not in [word(MESSAGES[q], 38) for q in LABELS[k]]:
            raise AssertionError((n, bits, value, tape))
        words.append(tape)
        if n == first+2:
            if tape[1:] != "00"+Y or bits[7] != "1" or bits[2] != tape[0]:
                raise AssertionError(("older suffix", tape, bits))
            if site is not None:
                tape = str(1-int(tape[0])) + tape[1:]
        tape = tick(tape, n)
    if words[first+5] not in (Y, Y+X):
        raise AssertionError("the older Y was lost")
    return change, tuple(words)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", choices=("10", "11"))
    parser.add_argument("--clear", type=int, choices=(174, 179))
    opts = parser.parse_args()
    flip, reads = replay(opts.pair, opts.clear)
    print("single edit", flip)
    for i, tape in enumerate(reads):
        print(f"{i:3}  {tape}")
