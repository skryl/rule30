"""A stationary mux, its causal predecessor and a five-state device on one tape."""
from dataclasses import dataclass, replace
from functools import lru_cache

from research.double_tape.rhythm.double_tape_rhythm import phase, select
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.general.recurrent_program.recurrent_program import CLOCK
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two.five_receiver.two_five_receiver import Program, RECEIVER, _clear, _inverse


@lru_cache(maxsize=24)
def _mux(n, device):
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected nonnegative strobe number")
    t = 11*n+6
    chunks = (t+12)//13
    slack = 13*chunks-t
    rounds = chunks+len(RECEIVER)
    span = rounds+len(device)+len(SEAL)+41
    # Each 1208 consumes 11 cells. Its two borrowed guard cells return
    # as a fixed suffix 10 (the high bits of 1208 and of 151).
    lead = ((11, 11, 1208),)*n+((6, 8, 151),)+((1, 2, 0),)*slack
    tail = tuple((13, 19, q) for q in RECEIVER+device+SEAL)
    origin = -6*chunks+slack+2
    delay = 8*((7*span-origin+47)//48)
    while True:
        turns = span+delay
        tape = _inverse(lead+tail+((13, 19, CLOCK),)*(41+delay), turns)
        if _clear(tape, turns, span):
            return Program(tape, turns, n, 8, 6, rounds, len(device))
        if delay >= 2048*span:
            raise AssertionError("uniform guard failed")
        delay = min(2*delay, 2048*span)


def consumer(n, maps=()):
    """The decision index and device determine every cell left of the data."""
    return _mux(n, tuple(q for f in maps for q in codes(compile_map(f))))


def mount(p, row, anchor):
    """Replace the controller. Preserve the entire right data, starting at anchor+9."""
    edge = anchor+9
    end = max(edge, row.start+len(row.data))
    return Row(p.tape+cone(row, edge, end), -66*p.turns, "10",
               cone(row, end, end+len(row.right)))


def socket(p, s):
    """Physical row for a double_tape_socket.Board, in the original ray coordinates."""
    y = mount(p, s.row, s.anchor)
    return replace(s, row=replace(y, start=y.start+s.anchor+9-p.data_site))


@dataclass(frozen=True)
class Trace:
    pins: tuple[int, ...]
    writes: tuple[tuple[int, int, int], ...]
    states: tuple[int, ...]
    edit: tuple[int, int] | None
    hits: tuple[int, ...]
    date: int


def replay(p, row, anchor, *, edit=False):
    """Optional one-cell causal comparison at the penultimate strobe only."""
    if edit and p.cycles == 0:
        raise ValueError("the causal comparison needs a previous strobe")
    x = mount(p, row, anchor)
    date = 13*p.turns+4
    end = date+23
    lo = -64-end
    raw = int(cone(x, lo, 73+end)[::-1], 2)
    pins, writes, states, hits = [], [], [], []
    change = None
    for t in range(end+1):
        if t <= p.contact:
            k, j = divmod(t, 11)
            pos = p.data_site-lo-t
            if j == 0:
                pins.append((raw >> pos) & 31)
                if k < p.cycles:
                    assert (raw >> (pos-13)) & 8191 == 4835
                else:
                    assert (raw >> (pos-8)) & 255 == 151
                if edit and k+1 == p.cycles:
                    if select(pins[-1]):
                        raise ValueError("the penultimate mux write must be low")
                    a = phase(pins[-1])
                    change = t+a, p.data_site+4-a
            if j in (4, 5, 6):
                if j == 4:
                    writes.append([])
                if change and t == change[0]:
                    raw ^= 1 << (change[1]-lo-t)
                writes[-1].append((raw >> (pos+4-j)) & 1)
        if 13*p.rounds <= t <= 13*(p.rounds+p.device) and (t-13*p.rounds) % 130 == 0:
            states.append(PACKETS.index(raw >> (6*(p.turns-t//13)-lo-t) & 255))
        if raw >> (-64-lo-t) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        raw ^= (raw >> 1) | (raw >> 2)
    return Trace(tuple(pins), tuple(map(tuple, writes)), tuple(states), change, tuple(hits), date)
