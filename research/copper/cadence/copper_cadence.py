"""Replay the eight unchanged Latch rules through the Cadence preface."""
from research.copper.chant.copper_chant import age, command, strobe, tape
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import signals
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode


def request(n, z):
    return tape(n, 0) + encode("0" + z) + "0"*6


def start_at(n, z):
    return command(n) + 8*(len(z)+1) + 30


def check(payload, n, z, extra=600):
    """Compare phase and tape including every step of a finite continuation."""
    p = latch(payload).program
    k = command(n)
    i = start_at(n, z)
    u = request(n, z)
    states = list(p.states(u, i+extra))
    triple = tuple(signals(w[0] for _, w in states if w))
    a = "001000000000"
    if states[k] != (2, encode("0"+z)+"0"*6+a+a):
        raise AssertionError("phase two")
    if states[i:] != list(p.states(encode("0"+z+"0"), extra)):
        raise AssertionError("continuation")
    if any(t < i+20 for t in triple):
        raise AssertionError("premature triple")
    d = age(0, u) - age(0, tape(n, 1))
    if d % (1 << (k+2)) != 1 << (k+1):
        raise AssertionError("rank")
    if 259*strobe(n)+331 >= age(1, states[1][1])-age(0, u):
        raise AssertionError("first continuation write already completed")
    return triple


if __name__ == "__main__":
    for body in ("000", "010"):
        print("resumed", "0"+body+"0", "at", start_at(0, body),
              "initial third highs", check("010", 0, body)[:4])
