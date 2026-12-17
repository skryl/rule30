"""Follow two new links as they form and test the return across both."""
from argparse import ArgumentParser

from research.moving.link.moving_link import locks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET

BASE = 0x5B81C8393AC16C9614BE5927AF46E5E17E22F16
WEST = "".join(str(c >> 11 & 1) for c in COLUMNS)


def initial(n, send, tail="0"):
    if n < 0:
        raise ValueError("negative distance")
    word = BASE | int(send) << 101
    return Row(f"{word:0269b}"[::-1], 41*n+1, WEST, tail)


def medium(t):
    return "".join(str(COLUMNS[-j] >> ((11+t) % 13) & 1) for j in range(1, 83))


def replay(n, send, backend="auto", *, diagnostic=False, tail="0"):
    """The optional veto operates on a copy, after sampling tick 106."""
    if diagnostic and not send:
        raise ValueError("diagnostic veto requires the sending branch")
    d = 41*n
    end = 430+129*n
    edit = (106, d+89) if diagnostic else None
    mode, rows = sample(initial(n, send, tail), [(t, 0, d+103) for t in range(end+1)],
                        backend, flip=edit)
    for t, r in enumerate(rows[:107]):
        want = medium(t)
        for width, arrival in ((41, 7), (82, 55)):
            if (r[d+1:d+1+width] == want[:width]) != (arrival <= t):
                raise AssertionError(("repair", t, width))
    path = (int(rows[0][d+102]), int(rows[53][d+91]), int(rows[106][d+89]))
    if path != (send, send, not send):
        raise AssertionError(("control cells", path))
    first = next((t for t, row in enumerate(rows) if row[:2] == "01"), None)
    broken = next((t for t in range(13, end+1) if rows[t-13][0] != rows[t][0]), None)
    if send and not diagnostic:
        if (first, broken) != (end-1, end):
            raise AssertionError(("timing", first, broken))
        for j in range(n+3):
            if int(rows[first-129*j][41*j+1:41*j+17][::-1], 2) != PACKET:
                raise AssertionError(("packet", j))
    else:
        if first is not None or broken is not None:
            raise AssertionError(("false alarm", first, broken))
        t = 107 if diagnostic else 106
        if (11+t-106, int(rows[t][d+83:d+94][::-1], 2)) not in set(locks()):
            raise AssertionError(("lock", t))
    for t in range(end):
        if int(rows[t][0]) != CLOCK >> ((11+n+t) % 13) & 1:
            raise AssertionError(("phase", t))
    return mode, first, broken


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--distance", type=int, default=0)
    args = parser.parse_args()
    for control in (0, 1):
        print("control", control, *replay(args.distance, control, args.backend))
    print("diagnostic veto", *replay(args.distance, 1, args.backend, diagnostic=True))
