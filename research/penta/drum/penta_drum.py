"""A fixed FIFO circuit with literal external delays and a 39-tick input pin."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.penta.cord.penta_cord import PACKETS, Schedule, seed, wired
from research.penta.print.penta_print import glyph
from research.penta.rail.penta_rail import display, frame, layout

LOW, HIGH = (0, 1), (1, 0)


def pins(payload, w):
    labels = "abcdefghij"
    recipe = layout(payload, list(zip(labels[::2], labels[1::2])))
    sources = dict(zip(labels, (s for pair in w for s in pair)))
    sources.update({"0": 0, "1": 1})
    return [sources[c] for c in recipe]


class Drum(Schedule):
    def gate(self, a, b):
        self.early([0, 0, a[1]])
        self.assign(b[1], 0)
        off = self.sample(7, 0)
        on = self.sample(8, -1)
        self.block += 1
        self.early([1, b[0], 0, a[0]])
        return on, off

    def check(self, old, mark, w):
        (saved,) = self.sweep(map(int, glyph(True, 0)), [8])
        self.early([saved[1][1], saved[3][1], saved[0][0], saved[4][1], saved[3][1]])
        alarm = self.gate(old, mark)
        carry = self.gate(old[::-1], mark[::-1])[::-1]
        for pair in w:
            carry = self.gate(carry, pair[::-1])
        fresh = self.gate(mark, HIGH)
        self.early([saved[1][0], saved[3][0], saved[0][1], saved[2][1], saved[3][0]])
        return alarm, carry, fresh


    def visit(self, payload, old, mark, w):
        alarm, carry, fresh = self.check(old, mark, w)
        starts = [8, 49, 98]+[147+41*k for k in range(len(payload))]
        children = self.sweep(pins(payload, w), starts)
        phase = self.sample(0, 0, 8)
        return carry, fresh, alarm, children, phase


def initial(r):
    return tuple((int(a), int(b)) for a, b in frame(r))


def plan(payload, tape, visits):
    if visits <= 0 or any(d not in range(5) for d in (*payload, *tape)):
        raise ValueError("expected digits 0 to 4 and a positive visit count")
    prefix = [(HIGH, initial("-"))]+[(LOW, initial(r)) for r in tape]
    old, reads, drum = LOW, [], Drum()
    for j in range(visits):
        if j < len(prefix):
            marker, w = prefix[j]
        else:
            parent, child = divmod(j-len(prefix), 3+len(payload))
            _, mark, _, children, _ = reads[parent]
            marker = mark if child == 0 else LOW
            w = children[child]
        visit = drum.visit(payload, old, marker, w)
        reads.append(visit)
        old = visit[0]
    return drum, reads


class Turn(NamedTuple):
    carry: bool
    marker: bool
    alarm: bool
    children: str
    phase: int


def replay(payload, tape, visits, backend="auto"):
    drum, reads = plan(payload, tape, visits)
    row = seed("", drum.block)
    mode, data = wired(row, drum.relative(), backend)
    if len(data) != drum.count:
        raise RuntimeError("incomplete output")

    def flag(pair):
        a, b = pair
        if data[a] == data[b]:
            raise AssertionError("lost complementary reading")
        return data[a] == "1"

    result = []
    for carry, mark, alarm, children, index in reads:
        phase = PACKETS.index(int(data[index:index+8][::-1], 2))
        slots = display(tuple((data[a], data[b]) for a, b in w) for w in children)
        result.append(Turn(flag(carry), flag(mark), flag(alarm), slots, phase))
    return mode, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", help="digits 0 to 4")
    parser.add_argument("tape", help="digits 0 to 4")
    parser.add_argument("visits", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, trace = replay(list(map(int, args.payload)), list(map(int, args.tape)),
                         args.visits, args.backend)
    print(name, "external delay and copy wires")
    print("visit  marker  children  phase  carry  alarm")
    for i, visit in enumerate(trace):
        print(f"{i:5}  {int(visit.marker):6}  {visit.children:>8}  "
              f"{visit.phase:5}  {int(visit.carry):5}  {int(visit.alarm):5}")
