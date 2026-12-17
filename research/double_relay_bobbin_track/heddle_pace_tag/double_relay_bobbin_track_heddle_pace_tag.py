"""Recover one complete generated pass of the two-rule tag table 10,010."""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.heddle_pace.double_relay_bobbin_track_heddle_pace import board, dates, signals
from research.general.orbits.orbits import sample

RULES = ("10", "010")
ORIGINAL = ((0, 11), (1, 12), (3, 19), (4, 20), (6, 28), (7, 28))


def receive(rows):
    """Scan three fixed sites, without the program, input or terminal date."""
    result = []
    ones = 0
    for t, w in enumerate(rows):
        # Rows cover -1 through 5, in spatial order.
        if w[0] != "0" or w[3] != "0":
            continue
        if len(result) < 2:
            if w[6] != "10"[len(result)]:
                raise ValueError("wrong frame")
        else:
            ones += int(w[6])
        result.append((t, w[6]))
        if ones == 3 and w[6] == "0":
            return result[2:]
    raise ValueError("incomplete frame or generated pass")


def replay(bits, *, east="", right="0", backend="auto"):
    x = board(bits, east, right)
    _, raw = sample(x, [(t, s, 1) for t, s in ORIGINAL], backend)
    _, rows = sample(x, [(t, -1, 7) for t in range(130)], backend)
    got = receive(rows)
    tape = "".join(b+str(1-int(b)) for b in bits)
    writers = [-1]*len(tape)
    result = []
    for k, b in enumerate(list(raw) + [a for _, a in got]):
        if b != tape[0]:
            raise AssertionError(("head", k, b, tape))
        if k >= 6:
            t, _ = got[k-6]
            if t != 23+11*(k-6) or writers[0] not in range(6):
                raise AssertionError(("rank", t, k, writers))
            result.append((t, b, writers[0]))
        rule = RULES[k % 2] if b == "1" else ""
        tape = tape[1:]+rule
        writers = writers[1:]+[k]*len(rule)
    if any(w < 6 for w in writers):
        raise AssertionError("stopped before the end of the first generated word")
    if tuple(signals("".join(w[4] for w in rows))[:4]) != dates(bits):
        raise AssertionError("wrong contact dates")
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    for time, symbol, parent in replay(parser.parse_args().bits):
        print(f"tick {time:3}   head {symbol}   writer {parent}")
