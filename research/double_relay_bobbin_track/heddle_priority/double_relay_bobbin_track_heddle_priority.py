"""Four independent initial sites drive the same future Heddle input."""
from argparse import ArgumentParser
from itertools import product

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install
from research.double_relay_bobbin_track.heddle_settle.double_relay_bobbin_track_heddle_settle import BASE, WAIT, RISE, HELD, use
from research.flare.first.flare_first import packed, step
from research.general.rule30.rule30 import binary

SITES = (300, 429, 565, 744)
TURNS = (77, 125, 191, 231)
SENSOR = {block[2:10]: label for label, block in
          (("wait", WAIT), ("rise", RISE), ("held", HELD))}


def board(v, east="", right="0"):
    """Only the four input sites differ. The free tail starts at 2808."""
    if len(binary(v)) != 4:
        raise ValueError("expected four binary digits")
    word = BASE + sum(int(b) << j for j, b in zip(SITES, v))
    return install(packed(word >> 2, 2806) + east, right)


def heard(column):
    """All eight-tick windows are examined, independent of arrival times."""
    return [(t, SENSOR[w]) for t in range(len(column)-7)
            if (w := column[t:t+8]) in SENSOR]


def check(v, east="", right="0", ticks=3003):
    """Replay one large cone and check all live windows and their replacements."""
    x = board(v, east, right)
    if ticks < 2772:
        raise ValueError("allow at least 2772 ticks")
    end = TURNS[v.index("0")] if "0" in v else None
    z = sum(x[j] << (j+ticks-2) for j in range(2-ticks, ticks+3))
    visits = []
    column = []
    for t in range(ticks+1):
        a = z >> (ticks-t) & 1
        column.append(str(a))
        if t % 11 == 0 and t//11 in TURNS and (end is None or t//11 <= end):
            w = z >> (ticks-t-11) & ((1 << 23)-1)  # sites -9 to 13
            b = int(v[len(visits)])
            if (a, w >> 13 & 1, w >> 17 & 1) != (0, 1, b):
                raise AssertionError(("contact", t, b))
            if (use(w, 0), use(w, 1)) != (1, 0):
                raise AssertionError(("replacement", t))
            visits.append((t, b))
        z = step(z)
    observed = "".join(column)
    expected = []
    reports = []
    for n in range(ticks//11+1):
        block = WAIT if end is None or n < end else RISE if n == end else HELD
        expected.append(block)
        if 11*n+9 <= ticks:
            reports.append((11*n+2, SENSOR[block[2:10]]))
    if observed != "".join(expected)[:ticks+1]:
        raise AssertionError("unexpected site 2")
    if heard(observed) != reports:
        raise AssertionError("detector missed a result or gave a spurious reading")
    return visits, observed


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("digits", nargs="?", default="1110")
    p.add_argument("--all", action="store_true")
    a = p.parse_args()
    for v in (map("".join, product("01", repeat=4)) if a.all else (a.digits,)):
        visits, col = check(v)
        print(v, "visits", visits, "rise window", [t for t, s in heard(col) if s == "rise"])
