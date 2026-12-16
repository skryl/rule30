"""Finite chronological observations followed by a silent rotating triple."""
from copper_carillon import CLEAR, WORDS, table
from double_relay_bobbin_track_latch import latch, replay as source
from double_relay_bobbin_weave import encode
from moving_reel_station import PERIOD, replay

SPIN = "0203"


def station(payload, word, n, turns=3):
    """Replay the stationary contacts on a finite truncation with the literal eastern rail."""
    samples = source(payload, word, n + 1).bits
    east = "".join(latch(payload).program.rules) + encode(word)
    maps = tuple(table(j, b == "1") for j, b in enumerate(samples)) + (SPIN,) * turns
    return replay(WORDS[CLEAR], maps, east=east)


def reports(trace):
    seen = set(trace.alarms)
    return tuple(t for t in trace.alarms if t + PERIOD in seen)


if __name__ == "__main__":
    for word in ("0", "01110"):
        trace = station("111", word, 21, 6)
        print(word, trace.backend, reports(trace), trace.triples[-6:])
