"""Two actual high returns per selected Walker command, with unlabelled dates."""

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps
from research.track.origin.track_origin import dates


def pairs(payload, word, commands):
    """Command index and two dates on the literal panel's moving tap."""
    scale = 1 << (8*len(word)+1)
    ticks = dates(payload, word, commands)
    for k, (p, t) in enumerate(zip(clock(payload, word, commands), ticks, strict=True)):
        if p.head == "1":
            unit = scale*((p.read-p.launch)//3)
            yield k, t, t+4*unit


def listen(stamps):
    """Indices of hits. The receiver knows neither the labels nor the scale."""
    elapsed = 0
    for i, step in enumerate(gaps(stamps), 1):
        if step << 13 < elapsed < (3*step) << 29:
            yield i
        elapsed += step


def main():
    for word in ("00000", "00100"):
        packets = list(pairs("010", word, 440))
        for n in (1, 9):
            stream = [(k, t) for i, (k, a, b) in enumerate(packets)
                      for t in ((a, b) if i % n == 0 else (b,))]
            print(word, "both every", n, "report commands",
                  [stream[i][0] for i in listen(t for _, t in stream)])


if __name__ == "__main__":
    main()
