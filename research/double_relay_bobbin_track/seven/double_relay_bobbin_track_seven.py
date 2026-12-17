"""Seven-phase stationary listener. The source-to-port link is an assumption.

The sparse trace evaluates exact installed tables at delivered highs.
--raw replays a single physical subslot, starting in checkpoint two.
"""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.latch_span.double_relay_bobbin_track_latch_span import highs
from research.track_chime.beat.track_chime_beat import BLOCK, SLOT, START, gate, outcome, pad, subslot
from research.track_chime.trio.track_chime_trio import advance, encode, table

ROUND = 7*BLOCK


def delay(literal=False, rounds=0):
    if rounds < 0:
        raise ValueError("negative delay")
    return (2**24-1 if literal else 0) + rounds*ROUND


def focus(m):
    j = m % 4
    return (2, 1, 0 if (m//4)*BLOCK % 7 == 5 else 3, 3)[j]


def parameters(m):
    # These are selectors of existing Trio tables, not the seven-phase dates.
    active = (m//4)*BLOCK % 7 == 5
    code = (26, 23, 26, 0)[m % 4] if active else 0
    return code, focus(m), focus(m+1)


def block(n, state, mask):
    """Four independent input bits, little-endian. Return state and requests."""
    if n < 0 or state not in range(4) or mask not in range(16):
        raise ValueError("invalid block, checkpoint or input bits")
    requests = []
    for j in range(4):
        args = parameters(4*n+j)
        _, r, q = args
        i = encode(r, state)
        if i == gate.OPEN:
            requests.append(j)
        label = outcome(i, bool(mask & (1 << j)))
        result = pad(table(*args)[label])
        state, = (s for s in range(4) if encode(q, s) == result)
    return state, requests


def listen(dates):
    """At each high return its number, residue, requests, and outgoing state."""
    state, previous = 0, -1
    for i, t in enumerate(dates):
        if t <= previous or t % BLOCK:
            raise ValueError("expected strictly increasing nonnegative block dates")
        previous = t
        state, requests = block(t//BLOCK, state, 15)
        yield i, t % 7, requests, state


def replay(m=24, state=2, east="001", *, backend="auto"):
    """Use the real data contacts, bridge, return and next alarm on one seed."""
    if state not in range(4) or m < 0:
        raise ValueError("invalid subslot or checkpoint")
    params = parameters(m)
    # Generic subslot treats state == pin as a request. Checkpoint 3 has
    # a separate alarm code and never requests, even on dummy pin 3.
    def lift(s):
        return 4 if s == 3 else s

    def packed(r, s):
        return encode(r, min(3, s))

    def update(s, code):
        return lift(advance(s, code))

    engine, contact, result, alarm, later = subslot(
        params, lift(state), east, backend, table(*params), packed, update, 4,
        after=table(*parameters(m+1)))
    return engine, contact, min(3, result), alarm, later


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--raw", action="store_true")
    parser.add_argument("--literal", action="store_true")
    parser.add_argument("--commands", type=int, default=600)
    parser.add_argument("--payload", default="010")
    parser.add_argument("--word", default="00000")
    args = parser.parse_args()
    if args.raw:
        for east in ("001", ""):
            engine, contact, state, alarm, later = replay(east=east)
            print(engine, "east", repr(east), "contact", contact, "checkpoint", state,
                  "alarms", START, alarm, SLOT+START, later)
        return
    times = highs(args.payload, args.word, args.commands, literal=args.literal,
                  delay=delay(args.literal))
    for i, phase, requests, state in listen(times):
        print("high", i, "phase", phase, "requests", requests, "checkpoint", state)
        if state == 3:
            break


if __name__ == "__main__":
    main()
