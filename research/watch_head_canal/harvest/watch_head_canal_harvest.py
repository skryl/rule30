"""Check Harvest command timing and the early Wire pulse controlling its report."""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program
from research.watch_head_canal.wire.watch_head_canal_wire_strip import WORDS, replay, upper, walk


def placement(m):
    if m < 0:
        raise ValueError("negative width parameter")
    scale = 1 << (3*(8+5*m))
    return (56*scale-1912350)//129+1


def check(word, m):
    """Use the proved transport distance, without allocating the full translated row."""
    if word not in WORDS:
        raise ValueError("expected three bits in program, first, second order")
    n = placement(m)
    p, tape = word[0], word[1:]
    table = Program((p, "", "001"+"0"*(5*m+2), "", ""))
    if walk(upper(word), 7) >> 37 != int("".join(table.rules)[::-1], 2):
        raise AssertionError("raw appendant mismatch")
    report = replay(word, n=n)[-1]
    for k, (phase, current) in enumerate(table.states(tape, 9+5*m)):
        if not current:
            if report is not None:
                raise AssertionError("stationary false positive")
            return k, None, None, None
        if phase == 3 and current[0] == "1":
            t = 8*(launch(3*k, current)-launch(0, tape))
            if report is None or not 0 < report-t <= 244 or k != 8+5*m:
                raise AssertionError("report timing mismatch")
            if replay(word, "mark", n=n)[-1] is not None:
                raise AssertionError("unmarked write veto failed")
            return k, t, report, report-t
    raise AssertionError("source bound expired")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("word", choices=WORDS)
    args = parser.parse_args()
    print("Station", placement(args.m))
    k, t, alarm, lag = check(args.word, args.m)
    print("Command", k, "marked launch", t, "first 01", alarm, "lag", lag)
