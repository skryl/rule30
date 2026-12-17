"""Five-phase sweeps with external literal wires and in-rule empty detection."""
from argparse import ArgumentParser
from functools import lru_cache
from subprocess import run
from typing import NamedTuple

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import EXE
from research.penta.print.penta_print import PACKETS, SLOTS, glyph
from research.penta.rail.penta_rail import display, frame, layout, weave
from research.general.recurrent.recurrent import LEFT, _evolve


def bits(x, width):
    return f"{x:0{width}b}"[::-1] if width else ""


@lru_cache(maxsize=1)
def dwell():
    """Clock plus one period in order from site -1 towards the west."""
    x = 140453
    head = f"{x:019b}"
    while len(head) < 873:
        bit = (_evolve(x << 1, 13) ^ (x >> 18)) & 1
        x = (x << 1 | bit) & ((1 << 26)-1)
        head += str(bit)
    tail = "".join(LEFT[(i+92-272) % len(LEFT)] for i in range(873, 873+len(LEFT)))
    return head, tail


def seed(commands, blocks, backend="auto"):
    """Initial cone [-57*blocks, 21*blocks+8). Only the first sweep is loaded."""
    head, tail = dwell()
    rem = 57*(blocks-len(commands))
    if rem < 0:
        raise ValueError("short cone")
    west = (head+tail*(1+rem//len(tail)))[:rem][::-1]
    if commands:
        high = 0
        for c in commands:
            for op in SLOTS[int(c)]:
                high = _evolve((high << 19) | op, 13)
        target = west+bits(high, 57*len(commands))
        west = inverse(39*len(commands), target, backend)
    return west+bits(PACKETS[0], 8)+"0"*(21*blocks)


class Schedule:
    """Static absolute events. Read IDs start at two, zero and one are constants."""

    def __init__(self):
        self.block = 0
        self.count = 2
        self.events = []

    def sample(self, tick, site, width=1):
        index = self.count
        self.events.append((self.block*39+tick, site-self.block*18, width))
        self.count += width
        return index

    def assign(self, source, tick):
        if not 0 <= source < self.count:
            raise ValueError("wire is not available")
        self.events.append((self.block*39+tick, -1-self.block*18, 0, source))

    def write(self, source, tick=0):
        self.assign(source, tick)
        self.block += 1

    def early(self, word):
        for c in word:
            self.write(int(c))

    def reset(self):
        self.write(1, 8)
        self.write(1)
        self.write(1, 8)
        self.write(0)

    def sweep(self, word, starts):
        """Record complementary outputs while running literal commands."""
        taps = {j+5*k for j in starts for k in range(5)}
        result = []
        for j, source in enumerate(word):
            if source is not None:
                self.assign(source, 0)
            if j in taps:
                off = self.sample(7, 0)
                on = self.sample(8, -1)
                result.append((on, off))
            self.block += 1
        if len(result) != len(taps):
            raise ValueError("tap outside sweep")
        return [result[i:i+5] for i in range(0, len(result), 5)]


    def finish(self, outputs):
        (saved,) = self.sweep(map(int, glyph(True, 0)), [8])
        self.reset()
        self.write(0)
        for child in outputs:
            for on, _ in child:
                self.write(on, 8)
                self.write(1)
                self.write(1, 8)
        self.early("00")
        alarm = self.sample(8, -1)  # Unedited 39-tick block
        self.block += 1
        self.reset()
        self.early([saved[1][0], saved[3][0], saved[0][1], saved[2][1], saved[3][0]])
        end = self.sample(0, 0, 8)
        return outputs, saved, alarm, end

    def relative(self):
        for t, x, *args in self.events:
            yield (t, x-t+57*self.block, *args)


def plan(payload, n, rounds):
    """Wire destinations depend only on payload, initial length and sweep number."""
    if rounds <= 0 or n < 0 or any(r not in range(5) for r in payload):
        raise ValueError("invalid payload, length or round count")
    width = 139+41*len(payload)
    labels = "abcdefghij"
    recipe = layout(payload, list(zip(labels[::2], labels[1::2])))
    offsets = [8, 49, 98]+[147+41*q for q in range(len(payload))]
    schedule, reads = Schedule(), []
    word = [None]*(width*n)
    for i in range(rounds):
        starts = [j*width+d for j in range(n) for d in offsets]
        outputs = schedule.sweep(word, starts)
        reads.append(schedule.finish(outputs))
        if i+1 < rounds:
            word = []
            for child in outputs:
                pins = dict(zip(labels, (s for pair in child for s in pair)))
                pins.update({"0": 0, "1": 1})
                word.extend(pins[c] for c in recipe)
            n = len(outputs)
    return schedule, reads


def wired(initial, events, backend="auto"):
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        row, clock, data = int(initial[::-1], 2), 0, list("01")
        for t, pos, size, *args in events:
            row = _evolve(row, t-clock)
            clock = t
            if size:
                data.extend(bits((row >> pos) & ((1 << size)-1), size))
            else:
                row = (row & ~(1 << pos)) | (int(data[args[0]]) << pos)
        return "python", "".join(data)
    text = initial+"\n"+"".join(" ".join(map(str, event))+"\n" for event in events)
    result = run([EXE, backend, "--wires"], input=text, capture_output=True, text=True, check=True)
    name, *samples = result.stdout.splitlines()
    return name, "01"+"".join(samples)


class Stage(NamedTuple):
    slots: str
    phase: int
    empty: bool


def replay(payload, tape, rounds, backend="auto"):
    if any(r not in range(5) for r in tape):
        raise ValueError("invalid tape")
    schedule, reads = plan(payload, len(tape), rounds)
    initial = seed(weave(payload, map(frame, tape)), schedule.block, backend)
    mode, data = wired(initial, schedule.relative(), backend)
    if len(data) != schedule.count:
        raise RuntimeError("missing observations")

    def decode(child):
        return tuple((data[a], data[b]) for a, b in child)

    result = []
    for outputs, saved, alarm, end in reads:
        phase = PACKETS.index(int(data[end:end+8][::-1], 2))
        if decode(saved) != frame(phase):
            raise AssertionError("lost the saved phase")
        result.append(Stage(display(map(decode, outputs)), phase, data[alarm] == "1"))
    return mode, result



if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", help="digits 0 to 4")
    parser.add_argument("tape", help="digits 0 to 4")
    parser.add_argument("rounds", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, states = replay(list(map(int, args.payload)), list(map(int, args.tape)),
                          args.rounds, args.backend)
    print(name, "with external assignments")
    for i, stage in enumerate(states, 1):
        print(i, "phase", stage.phase, "alarm", int(stage.empty), "slots", stage.slots)
