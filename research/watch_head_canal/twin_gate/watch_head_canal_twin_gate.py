"""A physical XOR and AND determine two different first dates or permanent silence."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS
from research.watch_head_canal.meter_thirteen_split.watch_head_canal_meter_thirteen_split import PAIRS, PROGRAM

BRASS = 0x42F133034DAC51EA5287FB42C34A13D00B55EE18707397B
LEFT = "".join(str(c >> 4 & 1) for c in COLUMNS)
INPUTS = tuple(f"{i:03b}" for i in range(8))


def install(uvw, right="0"):
    if uvw not in INPUTS:
        raise ValueError("expected three input bits")
    u, v, w = map(int, uvw)
    return Row(f"{BRASS:0188b}"[::-1]+f"{400+1024*u+64*v+w:011b}"[::-1],
               -163, LEFT, binary(right))


def date(k):
    if k < 8:
        return 17+(0, 1, 7, 8, 12, 14, 21, 31)[k]
    return 58+13*((k-8)//3)+(0, 5, 12)[(k-8) % 3]


def read(bits, k):
    def x(i):
        return bits[i+3]

    def inv(i):
        return str(1-int(x(i)))

    def slot(flag, *sites):
        return "".join(map(x, sites)) if flag == "1" else ""

    if k == 0:
        return x(26)+x(24)+inv(22)+x(21)
    if k == 1:
        return x(22)+x(21)+x(24)+slot(inv(25), 18)
    if k == 2:
        return x(20)+x(17)+slot(inv(23), 16)+x(18)
    if k == 3:
        return x(21)+slot(inv(22), 19)+x(18)+slot(inv(20), 16, 17)
    if k == 4:
        return slot(x(20), 16)+x(13)+slot(inv(18), 15, 14)
    if k == 5:
        return (inv(20)+x(20) if x(16) == "1" else "")+x(15)
    if k == 6:
        return slot(x(13), 12, 11)+inv(17)+x(10)
    if k == 7:
        return x(6)+slot(inv(10), 7)+slot(x(9), 9)
    if (k-8) % 3 == 0:
        if x(-3) == "1":
            return ""
        return slot(inv(6), 1)+x(3)+slot(x(5), 5)
    if (k-8) % 3 == 1:
        return slot(inv(1), 4)+x(2)
    return x(-2)+(slot(x(3), 2) if x(-2) == "1" else "")


@dataclass(frozen=True)
class Run:
    runner: str
    natural: str
    actual: str
    flips: tuple[tuple[int, int], ...]
    tapes: tuple[str, ...]
    trace: str
    alarm: int | None


def replay(uvw="000", *, set_pair=None, right="0", through=256, backend="auto"):
    if through < 84:
        raise ValueError("check through the last possible first date, at least tick 84")
    row = install(uvw, right)
    flips = ()
    if set_pair is not None:
        if set_pair not in PAIRS:
            raise ValueError("expected two bits A,B in that order")
        _, (ports,) = sample(row, [(17, 22, 5)], backend)
        flips = tuple((17, j) for j, d in zip((26, 22), set_pair) if ports[j-22] != d)
    runner, rows = sample(row, ((t, -3, 30) for t in range(through+1)), backend, flips=flips)
    natural = rows[17][29]+rows[17][25]
    edited = list(rows[17])
    for _, j in flips:
        edited[j+3] = str(1-int(edited[j+3]))
    rows[17] = "".join(edited)
    actual = rows[17][29]+rows[17][25]
    trace = "".join(r[0] for r in rows)
    i = trace.find("1001")
    alarm = i+3 if i >= 0 else None
    tapes = []
    while date(len(tapes)) <= through:
        k = len(tapes)
        tapes.append(read(rows[date(k)], k))
        if not tapes[-1]:
            break

    # The reference computation only checks measurements already made.
    u, v, w = map(int, uvw)
    assert natural == f"{u ^ v}{v & w}"
    assert actual == (set_pair if set_pair is not None else natural)
    a, b = map(int, actual)
    assert tapes == [s for _, s in PROGRAM.states(f"{a}1{1-b}0", len(tapes)-1)]
    assert alarm == (None if b else 71+13*a)
    assert trace[:17] == "00011111011101110"
    cut = alarm if alarm is not None else through+1
    assert all(int(trace[t]) == COLUMNS[3] >> ((4+t-17) % 13) & 1 for t in range(17, cut))
    assert b or not tapes[-1] and alarm == date(len(tapes)-1)
    return Run(runner, natural, actual, flips, tuple(tapes), trace, alarm)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("input", nargs="?", choices=INPUTS)
    cli.add_argument("--set-pair", choices=PAIRS, help="diagnostic A,B overwrite at tick 17")
    cli.add_argument("--right", default="0")
    cli.add_argument("--through", type=int, default=256)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for uvw in INPUTS if args.input is None else (args.input,):
        r = replay(uvw, set_pair=args.set_pair, right=args.right, through=args.through,
                   backend=args.backend)
        print(uvw, r.runner, "generated", r.natural, "edits", r.flips, "actual", r.actual,
              "first 1001", r.alarm, "tape", " ".join(s or "ε" for s in r.tapes[:15]))
