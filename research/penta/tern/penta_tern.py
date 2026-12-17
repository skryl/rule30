"""Tern. Compile a fixed Triad table to a five-phase delayed-copy board.

shuttle() uses the proved local return to skip empty tests. cone() evolves
the whole finite spacetime cone and uses just the fixed list of literal
wires. Both models still depend on the external copy schedule.
"""
from argparse import ArgumentParser
from collections import defaultdict
from typing import NamedTuple

from research.penta.cord.penta_cord import PACKETS, Schedule, dwell, seed, wired
from research.penta.counter.penta_counter import TRANSFER, alphabet, encode
from research.penta.triad.penta_triad import Token, alert, base, emit, toggle
from research.general.recurrent.recurrent import _evolve


def contact(packet, command, east=0):
    """One physical return at local origin 0. Low bits go west."""
    west = int(dwell()[0][:57], 2)
    word = west | (command << 56) | (packet << 57) | (east << 65)
    lamp = (_evolve(word, 8) >> 48) & 1
    return _evolve(word, 39) & 255, lamp


CONTACT = {(x, b): contact(x, b) for x in PACKETS for b in (0, 1)}


class Result(NamedTuple):
    packet: int
    children: tuple
    alarm: bool


def labels(n):
    return tuple((q, Token(layer, a)) for a in alphabet(n)
                 for layer in ("base", "relay", "clear") for q in (False, True))


class Board:
    """None in pins means leave the contact alone. All other entries are
    indices of a single positive input wire. A tap of -1 is the report.
    """

    def __init__(self, program, keys=None):
        self.keys = tuple(keys) if keys is not None else labels(len(program))
        self.index = {a: k for k, a in enumerate(self.keys)}
        if len(self.index) != len(self.keys):
            raise ValueError("duplicate label")
        tests, changes = defaultdict(list), []
        for j, (_, a) in enumerate(self.keys):
            if alert(program, a):
                tests[-1].append(j)
            for q in (False, True):
                for i, t in enumerate(emit(program, q, a)):
                    k = self.index[q, t]
                    tests[i, k].append(j)
            if toggle(program, a):
                changes.append(j)
        self.pins, self.taps = [], {}
        self.banks = defaultdict(list)
        self.probe(False, -1, tests[-1])
        for i in range(3):
            for k, (q, _) in enumerate(self.keys):
                self.probe(q, (i, k), tests[i, k])
        self.changes = set(changes)
        for j in changes:
            self.pins.extend([None, j, None, j, j])
        self.cache = {}

    def probe(self, q, dest, sources):
        word = [j for j in sources for _ in range(5)]
        front = 2 if q else 4
        self.pins.extend([None]*front+word)
        self.taps[len(self.pins)] = dest
        self.pins.extend([None]*5+word+[None]*(5-front))
        for j in sources:
            self.banks[j].append((front, dest))

    @staticmethod
    def collect(hits, packet):
        kids = [None]*3
        for dst in hits:
            if dst == -1:
                continue
            i, k = dst
            if kids[i] is not None:
                raise ValueError("multiple high labels")
            kids[i] = k
        return Result(packet, tuple(kids), -1 in hits)

    def full(self, packet, key):
        """Use all 39-tick returns, even the unused ones."""
        hits = []
        for t, pin in enumerate(self.pins):
            packet, lamp = CONTACT[packet, pin is not None and pin == key]
            if t in self.taps and lamp:
                hits.append(self.taps[t])
        return self.collect(hits, packet)


    def sparse(self, packet, key):
        """Skip whole untriggered probes and groups of five untouched pins.
        The two identities behind the skips are Tern.keep and Tern.identity.
        """
        if packet not in PACKETS[:2]:
            raise ValueError("invalid boundary state")
        if (packet, key) in self.cache:
            return self.cache[packet, key]
        start, hits = packet, []
        for front, dest in self.banks.get(key, ()):
            operations = [0]*front+[1]*5+[0]*5+[1]*5+[0]*(5-front)
            for i, c in enumerate(operations):
                packet, lamp = CONTACT[packet, c]
                if i == front+5 and lamp:
                    hits.append(dest)
            if packet != start:
                raise ValueError("probe changed the state")
        if key in self.changes:
            for c in (0, 1, 0, 1, 1):
                packet, _ = CONTACT[packet, c]
        result = self.collect(hits, packet)
        self.cache[start, key] = result
        return result

    def shuttle(self, initial, visits):
        """Compressed local replay. Incoming numbers select one-hot bundles."""
        if not initial or visits < 0:
            raise ValueError("empty input or negative duration")
        q, n, past = PACKETS[0], len(initial), []
        for j in range(visits):
            if j < n:
                key = initial[j]
            else:
                parent, child = divmod(j-n, 3)
                key = past[parent][child]
            if key is not None and key not in range(len(self.keys)):
                raise ValueError("bad key")
            r = self.sparse(q, key)
            q = r.packet
            past.append(r.children)
            yield r

    def layout(self, initial, visits):
        """Static list of contacts. No inspection of any measured data."""
        if not initial or visits < 1:
            raise ValueError("nonempty word and positive duration required")
        s, past = Schedule(), []
        for j in range(visits):
            if j < len(initial):
                sources = [int(k == initial[j]) for k in range(len(self.keys))]
            else:
                parent, child = divmod(j-len(initial), 3)
                sources = [past[parent][child, k] for k in range(len(self.keys))]
            taps = {}
            for t, pin in enumerate(self.pins):
                if pin is not None and sources[pin]:
                    s.assign(sources[pin], 0)
                if t in self.taps:
                    taps[self.taps[t]] = s.sample(8, -1)
                s.block += 1
            past.append(taps)
            taps["packet"] = s.sample(0, 0, 8)
        return s, past

    def cone(self, initial, visits, backend="auto"):
        s, past = self.layout(initial, visits)
        mode, tape = wired(seed([], s.block), s.relative(), backend)
        if len(tape) != s.count:
            raise ValueError("incomplete trace")
        answers = []
        for taps in past:
            k = taps["packet"]
            packet = int(tape[k:k+8][::-1], 2)
            answers.append(self.collect(
                [d for d, u in taps.items() if d != "packet" and tape[u] == "1"],
                packet))
        return mode, answers


def initial(board, pc, x, y):
    return tuple(board.index[False, a] for a in base(encode(pc, x, y)))


def example(backend="auto"):
    """A closed two-label restriction. Copy one report back twice."""
    token = base(encode(0, 0, 0))[0]
    board = Board((("halt",),), [(False, token), (True, token)])
    return board.cone([0], 5, backend)


if __name__ == "__main__":
    parser = ArgumentParser(description="Five-phase Tern with external positive delays")
    parser.add_argument("--cone", action="store_true")
    parser.add_argument("--visits", type=int, default=4000)
    args = parser.parse_args()
    if args.cone:
        name, data = example()
        print(name, data)
    else:
        b = Board(TRANSFER)
        print(len(b.keys), "labels,", len(b.pins), "blocks per token")
        for j, r in enumerate(b.shuttle(initial(b, 0, 0, 0), args.visits)):
            if r.alarm:
                print("first high at visit", j)
                break
        else:
            print("quiet for", args.visits, "visits")
