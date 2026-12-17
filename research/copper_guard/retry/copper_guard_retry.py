"""Later Siren delivery, finite source and component replays.

The complete scheduled installation and all-time detector rely on
the Lean proof. The native check samples a lower rank on the actual
28-cell header. It never reduces a Rule 30 update by periodicity.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import check_output

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, encode, target, trace
from research.copper_guard.march.copper_guard_march import replay
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

TAG = Target(Program(("", "01")), 0)
HEADER = "".join(target(TAG).program.rules)
HALF = (len(HEADER)+1)//2
P = 1 << (HALF.bit_length()+HALF)
DELTA = age(0, encode("0100"))-age(0, encode("010"))


@dataclass(frozen=True)
class Schedule:
    missed: tuple
    k: int
    tape: str
    earlier: int
    tick: int
    source: int
    due: int


def check(n):
    if n < 0:
        raise ValueError("negative retry index")
    skipped = 2+2*n
    k = 20+4*skipped
    positive = list(trace(TAG, "010", k+8))
    negative = list(trace(TAG, "0100", k+8))
    if len(positive) != k+9 or len(negative) != k+9:
        raise AssertionError("unexpected exhaustion")
    if positive[16].tape != "1000" or positive[16].appendant != FLAG:
        raise AssertionError("not a generated source mark")
    if any(e.burst for e in negative) or any(e.burst for e in positive[:17]):
        raise AssertionError("spurious burst")
    missed = []
    for j in range(skipped+1):
        i = 20+4*j
        e, a, b, c, d = positive[i:i+5]
        if (e.tape != FLAG*(j+1) or a.appendant != FLAG or b.appendant != FLAG
                or c.tape != "0"+FLAG*(j+2) or d.tape != FLAG*(j+2)):
            raise AssertionError("copy changed")
        if i < k:
            missed.append(i)
    if negative[k].tape != "1000":
        raise AssertionError("incorrect live control")
    times = []
    for word, seq in (("010", positive), ("0100", negative)):
        ts = [P*(age(i, e.tape)-age(0, encode(word))) for i, e in enumerate(seq)]
        if ts[0] or any(t >= u for t, u in zip(ts, ts[1:])):
            raise AssertionError("nonincreasing times")
        times.append(ts[k])
    t, earlier = times
    shift = age(0, encode("0100"))+t//P
    if t <= earlier or shift % (1 << 14) != (1 << 13):
        raise AssertionError("quiet sample improperly qualified")
    return Schedule(tuple(missed), k, positive[k].tape, earlier, t,
                    31+41*(t+1), t+72+129*(t+1))


def strip(phase):
    width = 128-len(HEADER)
    return int(HEADER[::-1], 2) << width | sum(
        ((COLUMNS[i] >> phase) & 1) << (width-i-1) for i in range(width))


def native_input():
    """Sample every 2^13 strobes through 2^16 on four independent strips."""
    args = [P << 13, 8]
    for phase in (4, 0, 1, 2):
        x = strip(phase)
        args.extend((x % (1 << 64), x >> 64))
    return " ".join(map(str, args))+"\n"


def calibrated(text):
    """Check the general timing lemma at k=14. No source trial occurs here."""
    rows = [list(map(int, r.split())) for r in text.splitlines()]
    if len(rows) != 9 or any(len(r) != 8 for r in rows):
        raise ValueError("incomplete strobe data")
    seq = [r[0] | r[1] << 64 for r in rows]
    tap = (seq[0] ^ seq[4]).bit_length()-1
    if seq[0] != strip(4) or not 0 <= tap < 128-len(HEADER):
        raise AssertionError("wrong clock or missing tap")
    if any((a ^ b) >> tap != 1 for a, b in zip(seq, seq[4:])):
        raise AssertionError("half period failure")

    def bit(s):
        if s % 8192:
            raise AssertionError("off sample")
        return seq[(s//8192) % 8] >> tap & 1

    k = 14
    d = next(j*DELTA for j in range(4)
             if bit((1 << k)+j*DELTA) != bit((1 << k)+(j+1)*DELTA))
    if not bit((1 << k)+d):
        d += 2 << k
    for data in (FLAG, FLAG*3, "0000"):
        if bit(d+age(k, data)) or not bit(d+DELTA+age(k, data)):
            raise AssertionError("nominal phase failed")
    if not bit(d+age(k, "1000")):
        raise AssertionError("quiet command failed")
    return tap-(128-len(HEADER)), d


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    args = parser.parse_args()
    for size in (0, 1):
        print(check(size))
    for contact in (2, 3):
        print("short relay", contact & 1, replay(contact), replay(contact, edit=True))
    if args.native:
        text = check_output([Path(args.native).resolve()], input=native_input(), text=True)
        print("rank-15 crossing on real header", calibrated(text))
