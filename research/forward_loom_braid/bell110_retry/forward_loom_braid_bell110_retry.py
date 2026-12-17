"""Replay two physical packets on the same ordinary Rule 30 orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.bell110_east.forward_loom_braid_bell110_east import (
    ARRIVAL, PERIOD, SENSOR, SIGN, START, WORD, board, hits, mux,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Trace:
    backend: str
    arrivals: tuple[str, ...]
    triples: tuple[str, ...]
    gates: tuple[int, ...]
    first: int | None
    starts_checked: int


def retry_row(idle=False, backend="auto"):
    x = board(2, east="1001", backend=backend)
    if not idle:
        return x
    j = -5-x.start
    return Row(x.data[:j]+"1"+x.data[j+1:], x.start, right=x.right)


def replay(*, idle=False, cancel=False, backend="auto"):
    if idle and cancel:
        raise ValueError("the intervention tests an open receiver")
    row = retry_row(idle, backend)
    end = 2*PERIOD+START
    qs = [(t, -890, 19) for t in range(end+len(WORD))]
    packets = (10047, 20130)
    qs.extend((t, 8, 5) for t in packets)
    for k in range(2):
        t = k*PERIOD+ARRIVAL
        qs.extend([(t, 6, 5), (t+7, 0, 8), (t+24, -9, 9)])
    qs.sort()
    name, samples = sample(row, qs, backend, flip=(20130, 8) if cancel else None)
    raw = dict(zip(qs, samples))
    arrivals = tuple(raw[t, 8, 5] for t in packets)
    if not idle and arrivals != ("11001", "11001"):
        raise AssertionError(("before any edit", arrivals))
    abc, gates = [], []
    for k in range(2):
        t = k*PERIOD+ARRIVAL
        header = raw[t, 6, 5]
        a = header[2:]
        g = int(raw[t+7, 0, 8][::-1], 2)
        ret = raw[t+24, -9, 9]
        if idle:
            if header != "11101" or g != 24 or ret[:8] != "00001000":
                raise AssertionError(("idle", k, header, g, ret))
        else:
            fire = mux(a)
            if header[:2] != "01" or g != 176-128*fire or ret != "0"*8+str(1-fire):
                raise AssertionError(("listening", k, header, g, ret))
        abc.append(a)
        gates.append(g)
    expected = () if idle or cancel else (end,)
    trace = "".join(raw[t, -890, 19][SENSOR+890] for t in range(end+len(WORD)))
    spatial = tuple(t for t in range(end+1) if raw[t, -890, 19] == SIGN)
    if hits(trace) != expected or spatial != expected:
        raise AssertionError((hits(trace), spatial, expected))
    return Trace(name, arrivals, tuple(abc), tuple(gates), expected[0] if expected else None, end+1)


def main():
    p = ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--idle", action="store_true")
    mode.add_argument("--cancel", action="store_true")
    args = p.parse_args()
    print(replay(idle=args.idle, cancel=args.cancel))


if __name__ == "__main__":
    main()
