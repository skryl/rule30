"""One fixed three-bit cyclic tag tape. Replay the Rule 30 cone directly."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY, PRELUDE, TAIL
from research.general.rule30.rule30 import Row

WORDS = {
    "": 0xF4C11A8E, "0": 0x10130E, "1": 0x50130E,
    "00": 0x20F698E, "01": 0x1AAA5A8E, "10": 0x24F698E, "11": 0x246A5A8E,
    "000": 0x7580B164E, "001": 0x7580F164E,
    "010": 0x1E4F98A2C18E, "011": 0x24BAE570E,
    "100": 0x424281CE, "101": 0x424681CE,
    "110": 0x3873FFF62C18E, "111": 0x100FEE570E,
}
VACANT = ((5, 4), (5, 21), (6, 61), (7, 5), (8, 52),
          (8, 244), (9, 106), (10, 116), (12, 362))


def encode(word):
    if word not in WORDS:
        raise ValueError("choose up to three input bits")
    return Row(PRELUDE[::-1]+f"{WORDS[word]:050b}"[::-1], -4, TAIL)


def tape(raw):
    """Read raw sites 0 through 24 in increasing order."""
    if any(int(raw[7:7+n][::-1], 2) == v for n, v in VACANT):
        return ""
    if raw[21] == "1":
        return raw[23]
    pair = raw[23]+raw[22]
    return pair+raw[19] if raw[12] == raw[14] == "0" else pair


@dataclass(frozen=True)
class Trace:
    runner: str
    tapes: tuple[str, ...]
    writes: tuple[int, ...]
    empty: int | None
    report: int | None


def replay(word, turns=5, backend="auto", edit=None):
    if turns < 1:
        raise ValueError("choose a positive number of turns")
    if edit is not None and not (
        (word in ("010", "110") and edit == 23)
        or (word in ("011", "111") and edit in (11, 24))
        or (word in ("000", "001") and edit == 22)
    ):
        raise ValueError("unsupported diagnostic")
    end = 11*turns+90
    flip = (11, edit) if edit else None
    engine, rows = sample(encode(word), [(t, -2, 27) for t in range(end+1)], backend, flip=flip)
    if edit:
        i = edit+2
        raw = rows[11]
        rows[11] = raw[:i]+str(1-int(raw[i]))+raw[i+1:]
    q, tapes, writes, empty = word, [], [], None
    for t, row in enumerate(rows):
        assert (row[:3] == "001") == (t % 11 == 0)
        if t % 11:
            continue
        phase = t % 22 == 11
        if t == 11 and edit:
            if edit == 23:
                q = "0"+q[1]
            elif edit == 22:
                q = "0"+str(1-int(q[1]))
            else:
                phase = False
        raw = row[2:]
        assert tape(raw) == q, (word, edit, t, q, tape(raw))
        tapes.append(q)
        if not q:
            empty = t
            break
        append = phase and q[0] == "1"
        assert (raw[23] == "1" and raw[11] != raw[24]) == append
        if append:
            writes.append(t)
        q = q[1:]+("01" if append else "")
    clock = "".join(row[5] for row in rows)
    report = next((t for t, b in enumerate(clock) if b != EARLY[t % 11]), None)
    hits = [t for t in range(4, len(rows)) if clock[t-4:t+1] == "11101"]
    spot = [t for t, row in enumerate(rows) if row[2:7] == "11011"]
    assert report == (None if empty is None else empty+21)
    assert hits == spot == ([] if report is None else [report])
    return Trace(engine, tuple(tapes), tuple(writes), empty, report)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--turns", type=int, default=5)
    cli.add_argument("--edits", action="store_true")
    opts = cli.parse_args()
    for w in WORDS:
        contacts = {"000": (22,), "001": (22,), "010": (23,), "110": (23,),
                    "011": (11, 24), "111": (11, 24)}.get(w, ()) if opts.edits else ()
        for site in (None, *contacts):
            r = replay(w, opts.turns, edit=site)
            print(r.runner, f"edit {site}" if site else "ordinary",
                  *[q or "ε" for q in r.tapes[:8]], "empty", r.empty, "report", r.report)
