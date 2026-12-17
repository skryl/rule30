"""Two initial cells select a direct pulse, a new link and pulse, or silence."""
from argparse import ArgumentParser

from research.moving.link.moving_link import locks
from research.moving.link_handoff.moving_link_handoff import PILOT, WEST
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET

BASE = 0xBDEB5E8FAF8A94B3E9B253D17CE74A


def initial(n, early, late, tail="0"):
    if n < 0:
        raise ValueError("negative distance")
    word = BASE | int(early) << 27 | int(late) << 92
    return Row(f"{word:0239b}"[::-1], 41*n+1, WEST, tail)


def replay(n, early, late, backend="auto", *, diagnostic=False, tail="0"):
    """Optionally restore the moved marker in a distinct diagnostic run."""
    if diagnostic and (early or not late):
        raise ValueError("veto requires a late launch")
    board = initial(n, early, late, tail)
    d = 41*n
    change = (53, d+72) if diagnostic else None
    end = 294+129*n
    mode, rows = sample(board, [(t, 0, d+73) for t in range(end+2)],
                        backend, flip=change)
    first = next((t for t, r in enumerate(rows) if r[:2] == "01"), None)
    want = 112+129*n if early else end if late and not diagnostic else None
    if first != want:
        raise AssertionError(("arrival", first, want))
    for t, row in enumerate(rows[:end+1 if want is None else want+1]):
        if int(row[0]) != CLOCK >> ((3+n+t) % 13) & 1:
            raise AssertionError(("clock", t))
    if not early:
        if int(rows[0][d+1:d+32][::-1], 2) != PILOT:
            raise AssertionError("missing initial marker")
        if rows[53][d+1:d+42][::-1] != WEST[:41]:
            raise AssertionError("missing link")
        if int(rows[53][d+42:d+73][::-1], 2) != PILOT ^ int(late) << 30:
            raise AssertionError("new marker")
        if want is None:
            t = 161 if diagnostic else 187
            if (t+2) % 13 != 7 or (7, int(rows[t][d+42:d+53][::-1], 2)) not in set(locks()):
                raise AssertionError(("lock", t))
    if want is not None:
        for j in range(n+1+int(not early)):
            if int(rows[want-129*j][41*j+1:41*j+17][::-1], 2) != PACKET:
                raise AssertionError(("packet", j))
        if rows[want+1][0] != "0":
            raise AssertionError("missing clock break")
    return mode, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--distance", type=int, default=5)
    args = parser.parse_args()
    for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
        print(a, b, *replay(args.distance, a, b, args.backend))
    print("diagnostic veto", *replay(args.distance, 0, 1, args.backend, diagnostic=True))
