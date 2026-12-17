"""Two finite-memory selectors on a natural FlareMark emitter.

One looks at six cells on the first qualifying pulse. The other uses
the four pulse cells and a short history of one of those four. Neither
selector gets the queue positions or timestamps used for diagnostics.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.coupler.flare_mark.coupler_flare_mark import MASK_DATES, board, launches, word
from research.general.orbits.orbits import sample

STARTS = (83, 677, 754, 985, 1040, 1084, 1150, 1229)
AT_WRITE = {word(i): t for i, t in enumerate(MASK_DATES)}
AT_POP = dict(zip((f"{i:03b}" for i in range(8)),
                  (999, 1131, 1230, 1461, 1021, 889, 1021, 999), strict=True))


def read(receiver):
    """Return (pulse index, two-cell decision, history decision).

    Each input string covers a-6 through a+18. The pulse ends the
    scan regardless of either decision. Indices are for reporting.
    """
    previous = deque(maxlen=24)
    for i, w in enumerate(receiver):
        if w[0] == w[3] == "0" and w[15:17] == "00":
            return i, w[23:25] == "10", len(previous) == 24 and previous[0] == "0"
        previous.append(w[16])
    return None, False, False


@dataclass(frozen=True)
class Observation:
    stage: str
    replacement: str | None
    catch: int | None
    pair_accepts: bool
    history_accepts: bool
    packet_starts: tuple
    first_double_zero_end: int | None
    first_spatial: int | None
    through: int
    backend: str


def replay(bit=1, links=0, *, stage="ordinary", replacement=None, backend="auto"):
    """Replay a single initial row and at most one diagnostic episode.

    Replacements are raw tap values in descending physical site order.
    They are applied after sampling the indicated row.
    """
    row = board(bit, links)
    a = row.start
    if stage != "ordinary" and not bit:
        raise ValueError("only a positive sender has a generated flag")
    if stage in ("write", "pop"):
        table, nominal, t, pins = (
            (AT_WRITE, "0110", 170, (19, 18, 16, 13)) if stage == "write"
            else (AT_POP, "010", 182, (18, 16, 13))
        )
        if replacement not in table:
            raise ValueError(f"expected {len(nominal)} raw bits in tape order")
        changes = [(t, a+t+j) for j, u, v in zip(pins, nominal, replacement, strict=True) if u != v]
        expected = table[replacement]
    elif stage in ("ordinary", "wire") and replacement is None:
        changes = [(1206, a+10)] if stage == "wire" else []
        expected = (2209 if changes else 1230) if bit else None
    else:
        raise ValueError("use ordinary, write, pop or wire and the appropriate raw bits")

    end = 2240 + 26*links
    receiver = [(i, a-6, 25) for i in range(end+1)]
    fixed = [(i, -2, 5) for i in range(end+1)]
    starts = launches(1, 3)
    if starts[1:] != ((170, "0110"), (182, "110"), (2878, "100110")):
        raise AssertionError("unexpected logical queue launches")
    taps = [(t, a+t+j, 1) for t in (170, 182) for j in (19, 18, 16, 13)]
    probes = sorted(receiver + fixed + taps)
    name, answers = sample(row, probes, backend, flips=changes)
    raw = dict(zip(probes, answers, strict=True))
    pins = "".join(raw[q] for q in taps)
    if bit and (pins[:4] != "0110" or (stage != "write" and pins[5:] != "010")):
        raise AssertionError(("generated bits", pins))

    strip = [raw[q] for q in receiver]
    if stage == "wire":
        if strip[1206][16] != "0":
            raise AssertionError("wire was not low before the edit")
        strip[1206] = strip[1206][:16]+"1"+strip[1206][17:]
    pulse, pair, past = read(strip)
    if pulse != expected or (pair, past) != (bool(bit and not changes),)*2:
        raise AssertionError(("pulse or selector", pulse, pair, past))

    upto = pulse if pulse is not None else end+1
    packets = tuple(i for i in range(upto) if strip[i][14:20] == "111101")
    if not changes and packets != (STARTS if bit else ()):
        raise AssertionError(("packet trace", packets))
    if any(strip[i+1][15:19] != "0000" for i in packets if i < end):
        raise AssertionError("wrong packet completion")

    signal = "".join(raw[q][-1] for q in fixed)
    zero = signal.find("00")
    first = None if zero == -1 else zero+1
    spatial = next((i for i, q in enumerate(fixed) if raw[q].startswith("0011")), None)
    if first != (None if pulse is None else pulse+30+26*links):
        raise AssertionError(("first vertical pair", first))
    if spatial != (None if first is None else first+1):
        raise AssertionError(("first spatial alarm", spatial))
    return Observation(stage, replacement, pulse, pair, past, packets, first, spatial, end, name)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--links", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for b in (0, 1):
        print(replay(b, args.links, backend=args.backend))
    print(replay(links=args.links, stage="wire", backend=args.backend))
    for key, source in (("write", AT_WRITE), ("pop", AT_POP)):
        for bits in sorted(source):
            print(replay(links=args.links, stage=key, replacement=bits, backend=args.backend))
