"""A recurring nonlinear packet and controlled writes in a growing word."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_train as train
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Panel:
    e: int
    d: int
    q: int
    s: int
    w: int
    t: int

    def __post_init__(self):
        if any(b not in (0, 1) for b in (self.e, self.d, self.q, self.s, self.w, self.t)):
            raise ValueError("nonbinary operand")

    def word(self):
        return f"{self.t}{self.w}{self.q}{self.s}111010001{self.d}0{1-self.e}001"

    def next(self):
        fire = self.e & (1-self.d)
        shift = ((1-self.s) | self.q) if fire else ((self.s ^ self.q) & self.d & (1-self.e))
        return Panel(self.e, self.d, self.q, self.s ^ fire, self.w ^ (self.s & fire), self.t ^ shift)

    def collision(self):
        return f"{self.s ^ self.e}0{self.e & self.d}{(1-self.e) & self.d}"

    def choice(self):
        if self.e:
            return 0 if self.d else (1-self.w if self.q else self.t)
        if self.d:
            return self.s ^ (int(self.t == self.w) if self.q else self.t)
        return int(self.s == self.q)


def run_east(word, ticks):
    """All suffixes evolve autonomously in the frame moving one site east per tick."""
    z = int(binary(word)[::-1], 2)
    for _ in range(ticks):
        z ^= (z >> 1) | (z >> 2)
    return format(z, f"0{len(word)}b")[::-1]


def replay(p, data, count, western=(1, 0), backend="auto"):
    if count < 0:
        raise ValueError("negative count")
    west = train.register(*western)
    initial = west + binary(data) + p.word()
    windows, expected = [], []
    current = initial
    history = []

    def need(t, start, cells):
        windows.append((t, start, len(cells)))
        expected.append(cells)

    for k in range(count+1):
        tick, pos = 256*k, 11+len(data)-128*k
        if current != west + data + p.word():
            raise AssertionError(("interface", k))
        history.append((p, data[-1:] or None))
        need(tick, -128*k-8, "00010001" + current + "000")
        if k == count:
            break
        need(tick+8, pos+11, p.collision())
        need(tick+9, pos+12, f"{p.next().s}{p.d}")
        for _ in range(32):
            current = train.send(current)
        revised = current[11:-19]
        if len(revised) != len(data)+384 or revised[384:] + p.next().word() != run_east(data+p.word(), 256):
            raise AssertionError(("controlled refresh", k))
        if data and int(revised[-1]) != int(data[-1]) ^ p.choice():
            raise AssertionError(("end cell", k))
        data, p = revised, p.next()
    engine, rows = sample(Row(initial, left="1000"), windows, backend)
    if len(rows) != len(expected):
        raise AssertionError("missing samples")
    for w, actual, goal in zip(windows, rows, expected):
        if actual != goal:
            raise AssertionError(("physical row", w))
    return engine, 256*count, len(data), history


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cycles", nargs="?", type=int, default=8)
    parser.add_argument("--panel", default="101000", help="six bits in EDQSWT order")
    parser.add_argument("--data", default="0100101")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    panel = Panel(*map(int, binary(args.panel)))
    name, t, size, trace = replay(panel, args.data, args.cycles, backend=args.backend)
    print(f"{name}  cycles={args.cycles}  tick={t}  width={size}")
    print("WS=" + " ".join(f"{state.w}{state.s}" for state, _ in trace))
    print("end=" + " ".join(bit or "-" for _, bit in trace))
