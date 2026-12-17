"""Two autonomous 0110 receivers, with and without feedback after total loss."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.busy.tag_relay_apex_busy import GATE, NEXT, SENSOR
from research.tag_relay_apex.overview.tag_relay_apex_land import LAND, TICKS as LAND_TICKS, _clock
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import detect
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, MESSAGES, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, period
from research.tag_relay_apex.siren.tag_relay_apex_siren import source_step


@dataclass(frozen=True)
class Receiver:
    spins: int
    keys: tuple
    seeds: tuple

    @property
    def visit(self):
        return period(self.spins)

    @property
    def message(self):
        d = distance(self.spins)
        return 3522+10*d, d-1182

    def phase(self, seed):
        return self.seeds[("1", "10", "0", "").index(seed)]

    @lru_cache(maxsize=2)
    def controls(self):
        """Western keys and clock, computed once for all inputs and fault schedules."""
        state = MESSAGES[0]
        pieces = []
        for key, width, ticks in tuple((k, 19, 13) for k in self.keys)+LAND[2:]:
            state, trace = _clock((state << width) | key, ticks)
            pieces.append((word(key, width), trace))
        face = ""
        for patch, trace in reversed(pieces):
            face = preload(face, len(trace), trace, "python")+patch
        _, edges = _clock(int(face[::-1], 2) | MESSAGES[0] << len(face), LAND_TICKS)
        return face, edges

    def issue(self, future, backend):
        d = distance(self.spins)
        west = future
        for _ in range(self.spins):
            west = preload(west, 16, SPIN_CLOCK, backend)+word(SPIN, 23)
        face, edges = self.controls()
        west = preload(west, LAND_TICKS, edges, backend)+face
        west = preload(west, TICKS, clock(), backend)+word(FACE, WIDTH)[:-2]
        x = 75-(1736+9*d)-2
        rim = tuple(stock(x+11*t)+2*stock(x+11*t+1) for t in range(101))
        result = load(preload(west, 1500+10*d, rim, backend)+panel(d), backend)
        if len(result) != len(future)+self.visit:
            raise AssertionError("wrong command width")
        return result

    @lru_cache(maxsize=10)
    def tape(self, steps, backend="auto"):
        if steps < 0:
            raise ValueError("negative visit count")
        return self.issue(self.tape(steps-1, backend), backend) if steps else "010011"

    def board(self, seed, steps, right="0", backend="auto"):
        phase = self.phase(seed)
        west = self.tape(steps, backend)
        return Row(west+word(PHASES[phase], WIDTHS[phase]), -len(west), right=right)


RETRY = Receiver(6, (425737, 273464), (11, 2, 3, 7))
RECLOSE = Receiver(4, (244907, 523775), (7, 3, 2, 14))


@dataclass(frozen=True)
class Visit:
    phase: int
    gate: str
    wire: str
    sent: str
    received: str
    arriving: int
    source: str
    appended: str


@dataclass(frozen=True)
class Trial:
    visits: tuple
    hits: tuple
    remaining: str


def decode(receiver, q):
    """Head, write, pending flag and actual full erasure from the return message."""
    if receiver == RETRY:
        flag = q[13] == "1" and q[28] == "0"
        empty = q[0] == "0" and q[22] == "1"
        main, marked = q[1] == q[14] == "1", q[0] == q[2] == "1"
        waiting = q[0] == "1" and q[26] == "0"
        erased = q[0] == q[32] == "0"
    else:
        flag = q[1] == q[5] == "1"
        empty = q[0] == "0" and q[9] == "1"
        main, marked = q[1] == "0" and q[5] == "1", q[0] == "1" and q[13] == "0"
        waiting = q[0] == "0" and q[23] == "1"
        erased = q[1] == "1" and q[25] == "0"
    head = "" if empty else "0110" if flag else "1000" if main or marked else "0000"
    write = "01100110" if flag else "0110" if marked else "10000000" if main else ""
    return head, write, waiting, erased


def replay(seed="1", steps=7, *, receiver=RETRY, nick=(), blank=(), right="0", backend="auto"):
    """Simulate clears directly, including requested clears on already silent rows."""
    nick, blank = frozenset(nick), frozenset(blank)
    if receiver not in (RETRY, RECLOSE) or steps < 1 or nick & blank or any(
            n not in range(steps) for n in nick | blank):
        raise ValueError("expected positive visits and disjoint, in-range fault sets")
    row = receiver.board(seed, steps+1, right, backend)
    w = receiver.visit
    end = steps*w+3193
    tick, lo = receiver.message
    z = int(cone(row, row.start, end+182)[::-1], 2)
    column = bytearray(end)
    boundary, strip, sent, received, messages = [], [], [], [], []
    for t in range(end):
        n, s = divmod(t, w)
        origin = -row.start-t
        if s == 0:
            boundary.append(z >> origin & ((1 << max(WIDTHS))-1))
            if n == steps:
                west = receiver.tape(1, backend)
                if origin != len(west) or z & ((1 << origin)-1) != int(west[::-1], 2):
                    raise AssertionError("western continuation changed")
        if s == GATE[0] and n < steps:
            strip.append(word(z >> (origin+GATE[1]) & 31, 5))
        if s == NEXT[0] and n < steps:
            j = origin+NEXT[1]
            sent.append(word(z >> j & 15, 4))
            if n in nick:
                z &= ~(2 << j)
            if n in blank:
                z &= ~(6 << j)
            received.append(word(z >> j & 15, 4))
        if s == tick:
            messages.append(z >> (origin+lo) & ((1 << 38)-1))
        column[t] = 48+(z >> (origin+SENSOR[1]) & 1)
        z ^= (z >> 1) | (z >> 2)

    # Check the raw measurements against the source and the stationary detector.
    phases = [next(i for i, p in enumerate(PHASES) if v % (1 << WIDTHS[i]) == p)
              for v in boundary]
    bits = "".join(b+"000" for b in seed)
    out, expected = [], []
    for n, msg in enumerate(messages):
        head, write, waiting, erased = decode(receiver, word(msg, 38))
        after, emitted = source_step(bits, n)
        if head != bits[:4] or write != emitted or waiting != (bits == "00000110"):
            raise AssertionError(("head or write", n, bits, head, emitted, write))
        gate, wire = strip[n][0], strip[n][1:]
        if (wire == "0110") != (head == "0110") or (gate == "0") != (phases[n] == 5):
            raise AssertionError(("wire or gate", n, wire, gate))
        if sent[n] != ("0110" if gate == "0" and wire == "0110" else "0000"):
            raise AssertionError(("forwarding", n, sent[n]))
        if erased != (sent[n] == "0110" and received[n] == "0000"):
            raise AssertionError(("erasure", n, sent[n], received[n]))
        if received[n] != "0000":
            expected.append(n*w+2104)
        if wire == "0110" and phases[n+1] != (9 if erased and receiver == RECLOSE else 5):
            raise AssertionError(("next gate", n, phases[n+1]))
        out.append(Visit(phases[n], gate, wire, sent[n], received[n],
                         MESSAGES.index(msg), bits, write))
        bits = after
    column = column.decode("ascii")
    hits = detect(column, 9)
    if hits != tuple(expected) or hits != detect(column, 9, dense=True):
        raise AssertionError(("all-alignment scan", hits, expected))
    return Trial(tuple(out), hits, bits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=("1", "10", "0", ""), nargs="?", default="1")
    parser.add_argument("--reclose", action="store_true")
    parser.add_argument("--steps", type=int, default=7)
    parser.add_argument("--nick", type=int, nargs="+", default=[])
    parser.add_argument("--blank", type=int, nargs="+", default=[])
    args = parser.parse_args()
    mode = RECLOSE if args.reclose else RETRY
    result = replay(args.seed, args.steps, receiver=mode, nick=args.nick, blank=args.blank)
    print("visit  tick   phase  gate  wire  sent  received  arrival  appended  source")
    for k, r in enumerate(result.visits):
        print(f"{k:5} {k*mode.visit:6} {r.phase:6} {r.gate:5} {r.wire:5} {r.sent:5} {r.received:9}"
              f" {r.arriving:7}  {r.appended or '-':9} {r.source or '-'}")
    print("Unclocked starts", result.hits)
