"""An eleven-tick word for the stationary three-appendant tag program."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.tag_relay_apex.tag.tag_relay_apex_tag import PERIOD, WORDS, board, step, tape

SITE = -884
OFFSET = 2107
PATTERN = "10011100101"
COPIES = (15567, 16628, 16171, 15346, 14408, 14407, 14406, 14405, 16334, 15177)


def starts(data):
    return tuple(t for t in range(len(data)-len(PATTERN)+1) if data.startswith(PATTERN, t))


def replay(i, visits=6, *, right="0", backend="auto"):
    if visits < 1:
        raise ValueError("expected a positive number of visits")
    # 884 sites for the column, plus ten more for crossing windows.
    tail = tape(1, backend=backend)[SITE+1-len(PATTERN):]
    row = board(i, visits, tail, right=right, backend=backend)
    points = ((t, SITE, 1) for t in range(visits*PERIOD+len(PATTERN)-1))
    engine, raw = sample(row, points, backend)
    trace = "".join(raw)
    times = starts(trace)
    w, expected = WORDS[i], []
    for k in range(visits):
        if not w:
            expected.append(k*PERIOD+OFFSET)
        w = step(w, k)
    if times != tuple(expected):
        raise AssertionError((i, times, expected))
    return engine, times, trace


def certificates(backend="auto"):
    """Reproduce low-bit-first proof constants from a nonempty orbit."""
    x = board(3, 3, tape(1, backend=backend)[SITE:], backend=backend)
    windows = ((14285, -2231, 1348), (15944, -1932, 1049), (16992, -1272, 1437))
    _, trace = sample(x, ((t, SITE, 1) for t in range(3*PERIOD)), backend)
    for k, label in ((0, "cut"), (2, "print")):
        _, raw = sample(x, ((t+k*PERIOD, j, w) for t, j, w in windows), backend)
        for name, bits in zip(("inbound", "receive", "west"), raw, strict=True):
            yield label, name, hex(int(bits[::-1], 2))
        dates = (14285, 15632, 15944, 16992, 17380)
        for j, name in enumerate(("lane", "face", "receipt", "finish")):
            bits = trace[k*PERIOD+dates[j]:k*PERIOD+dates[j+1]]
            yield label, name, hex(int("".join(bits)[::-1], 2))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("phase", type=int, choices=range(16), nargs="?", default=1)
    cli.add_argument("--visits", type=int, default=6)
    cli.add_argument("--certificates", action="store_true")
    args = cli.parse_args()
    if args.certificates:
        for record in certificates():
            print(*record)
    else:
        engine, times, _ = replay(args.phase, args.visits)
        print(engine, args.visits*PERIOD, "consecutive start times")
        print("tape", repr(WORDS[args.phase]), "empty signals", times)
