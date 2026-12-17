"""Detect pass, first-one clear and complete clear on site −871 alone."""

from functools import lru_cache

from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import probes

SITE = -871
EARLY = (0, 437, 851, 1265, 1680, 1900)
LATE = (2283, 2288, 2289, 2292)
STATUS = {"01": "pass", "11": "nick", "00": "blank"}


@lru_cache(maxsize=16)
def offsets(m=9):
    return EARLY + LATE + tuple(2138+j for j in probes(m))


def classify(column, m=9):
    """All complete matching starts with status, from one raw bit stream."""
    checks = offsets(m)
    result = []
    for t in range(len(column)-checks[-1]):
        if column[t] != "1":
            continue
        status = STATUS.get(column[t+2075:t+2077])
        if status is not None and all(column[t+j] == "1" for j in checks[1:]):
            result.append((t, status))
    return tuple(result)


def detect(column, m=9):
    return tuple(t for t, _ in classify(column, m))


def replay(seed="1", steps=6, *, nick=(), blank=(), right="0", backend="auto"):
    """Run the Guardian board and test all starts on the one physical column."""
    from research.tag_relay_apex.guardian.tag_relay_apex_guardian import INITIAL, PERIOD, board
    from research.tag_relay_apex.rescue.tag_relay_apex_rescue import columns
    from research.tag_relay_apex.siren.tag_relay_apex_siren import source_step

    nick, blank = tuple(nick), tuple(blank)
    row = board(INITIAL[seed], steps+1, "101100", right=right, backend=backend)
    # One extra block in the two-column recorder covers Solo's final probe.
    _, col = columns(row, PERIOD, steps, nick=nick, blank=blank, m=10)
    result = classify(col[:PERIOD*steps+offsets()[-1]])
    bits = "".join(b+"000" for b in seed)
    expected = []
    for n in range(steps):
        if bits.startswith("0110"):
            kind = "blank" if n in blank else "nick" if n in nick else "pass"
            expected.append((PERIOD*n, kind))
        bits, _ = source_step(bits, n)
    if result != tuple(expected):
        raise AssertionError(("unexpected reports", result, expected))
    return result


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=("1", "10", "0", ""), nargs="?", default="1")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--blank", nargs="*", type=int, default=[])
    parser.add_argument("--nick", nargs="*", type=int, default=[])
    args = parser.parse_args()
    print("Authentic launches on site −871", replay(args.seed, args.steps, nick=args.nick, blank=args.blank))
