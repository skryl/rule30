"""Pilot, a prepared empty-tape inspection of a genuine moving Queue.

Only installation takes the generation budget. The stationary test
compares site zero to itself thirteen ticks earlier on every tick.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, WALL, tick, verify_safe
from research.watch_head_canal.parity.watch_head_canal_parity import fit_trace

SHELL = 0x18897C8
HIGH = SHELL | (1 << 30)


def expanded(program, source, start):
    """Each stage hands letters directly to the next fold."""
    def read():
        for k, bit in enumerate(source(), start):
            if bit == "1":
                yield from program.rules[k % len(program.rules)]
    return read


def plan(program, word, depth):
    """No final tape, final symbol, emptiness test or marked slot."""
    if depth < 0:
        raise ValueError("negative depth")
    binary(word)
    source = lambda: iter(word)
    index = age = 0
    for _ in range(depth):
        stop = index + sum(1 for _ in source())
        end = stop
        for k, bit in enumerate(source(), index):
            age += (1 if bit == "1" else 3) << (3*k)
            if bit == "1":
                rule = program.rules[k % len(program.rules)]
                age += body(rule) << (3*end)
                end += len(rule)
        source = expanded(program, source, index)
        index = stop
    return index, age


def gates(high):
    """Fresh adversarial bit each tick, reducing to six free high bits."""
    width, states, limit = (33, {HIGH}, 55) if high else (31, {SHELL}, 44)
    for t in range(limit+1):
        yield width, tuple(sorted(states))
        if t == limit:
            if high:
                if width < 16 or any(x % 65536 != PACKET for x in states):
                    raise AssertionError("no packet")
            elif width < 11 or any(x % 2048 not in SAFE for x in states):
                raise AssertionError("no lock")
            return
        c = COLUMNS[0] >> ((8+t) % 13) & 1
        if not c and any(x & 1 for x in states):
            raise AssertionError("early opening")
        states = {tick(x | a << width, c) % (1 << width)
                  for x in states for a in (0, 1)}
        ref, delta = min(states), 0
        for x in states:
            delta |= x ^ ref
        if delta:
            width = min(width, (delta & -delta).bit_length()+5)
            states = {x % (1 << width) for x in states}


@dataclass(frozen=True)
class Slot:
    index: int
    age: int
    multiplier: int
    period: int
    distance: int
    upper: int
    extra: int

    @property
    def time(self):
        return self.period*self.age

    @property
    def stations(self):
        return self.time+5+13*self.extra

    @property
    def base(self):
        return 41*self.stations

    @property
    def arrival(self):
        return self.time+55+129*self.stations


def select(program, word, depth=1, extra=0):
    """Choose the multiplier on an input-free reference for this address."""
    if extra < 0:
        raise ValueError("negative extra distance")
    index, age = plan(program, word, depth)
    z = "".join(program.rules)
    base = 1 << max(1, len(z))
    j = 3*index
    power = base << (j+2)
    encoded = 1 | (int("0"+z[::-1], 2) << 1) | (1 << (len(z)+1))
    seed = evolve(encoded, 1) | 1
    ref = seed << (2*power)
    distance = 2*power+1-(ref ^ evolve(ref, power)).bit_length()
    turn = evolve(seed << distance, power//2) & 1
    scale = 2*turn+1
    phase = scale*launch(0, word)+((4-scale) << j)
    upper = evolve(seed << distance, base*phase)
    return Slot(index, age, scale, base*scale, distance, upper, extra)


def install(s):
    """Fit strictly lower sites using two boundary bits *before* inspection."""
    y = s.upper
    boundaries = []
    for _ in range(s.time):
        boundaries.append(y & 3)
        y = evolve(y, 1)
    width = s.base+30-s.time
    wall = "".join(str(COLUMNS[k % 533] >> 8 & 1) for k in range(width-30))
    target = int(wall, 2) | SHELL << (width-30)
    patch = fit_trace(boundaries, target, width)
    return Row(f"{patch | s.upper << width:b}"[::-1], 1, WALL)


@dataclass(frozen=True)
class Replay:
    slot: Slot
    backend: str
    tip: int
    terminal: str
    loss: int | None
    through: int


def physical(program, word, depth=1, extra=0, backend="auto", veto=False):
    """Replay the complete preparation using ordinary Rule 30 updates."""
    s = select(program, word, depth, extra)
    x = install(s)
    # Separate model checks after installation.
    history = list(program.states(word, s.index))
    terminal = history[-1][1]
    if len(history) != s.index+1 or launch(0, word)+s.age != launch(3*s.index, terminal):
        raise AssertionError("age")
    b, t = s.base, s.time
    pin = b+31-t
    end = s.arrival+14
    requests = {(u, pin+u, 2) for u in range(t+1)}
    requests.update((u, 0, 2) for u in range(end+1))
    requests.update(((t, b+1, 33), (t+55, b+1, 16), (t+44, b+1, 11)))
    z = "".join(program.rules)
    headers = []
    if z:
        for k, (_, tape) in enumerate(history):
            u = s.period*(launch(3*k, tape)-launch(0, word)+1)-1
            headers.append((u, pin+s.distance+1+u, len(z)))
        requests.update(headers)
    windows = sorted(requests)
    edit = (t, b+31) if veto and not terminal else None
    mode, rows = sample(x, windows, backend, flip=edit)
    raw = dict(zip(windows, rows, strict=True))
    if any(raw[r] != z for r in headers):
        raise AssertionError("damaged header")
    y = s.upper
    for u in range(t+1):
        if int(raw[u, pin+u, 2][::-1], 2) != y & 3:
            raise AssertionError("damaged ray")
        y = evolve(y, 1)
    key = int(raw[t, b+1, 33][::-1], 2)
    tip = key >> 30 & 1
    if (key % (1 << 30) != SHELL or tip != int(not terminal)
            or (tip and key != HIGH)):
        raise AssertionError("incorrect delimiter")
    succeeds = bool(tip and not veto)
    if succeeds:
        if int(raw[t+55, b+1, 16][::-1], 2) != PACKET:
            raise AssertionError("no packet")
    elif int(raw[t+44, b+1, 11][::-1], 2) not in SAFE:
        raise AssertionError("no lock")
    first = next((u for u in range(end+1) if raw[u, 0, 2] == "01"), None)
    loss = next((u for u in range(13, end+1)
                 if raw[u, 0, 2][0] != raw[u-13, 0, 2][0]), None)
    if (first, loss) != ((s.arrival, s.arrival+1) if succeeds else (None, None)):
        raise AssertionError("receiver")
    return Replay(s, mode, tip, terminal, loss, end)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--rules", default="0", help="comma-separated appendants")
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--veto", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--plan", action="store_true", help="just count commands and strobes")
    a = parser.parse_args()
    p = Program(tuple(a.rules.split(",")))
    if a.plan:
        print("commands and elapsed strobes", *plan(p, a.word, a.depth))
        return
    verify_safe()
    for bit in (False, True):
        list(gates(bit))
    r = physical(p, a.word, a.depth, a.extra, a.backend, a.veto)
    s = r.slot
    print("commands", s.index, "age", s.age, "rate", s.period)
    print("tick", s.time, "site", s.base+31, "tape", r.terminal or "empty", "tip", r.tip)
    print("backend", r.backend, "replayed through", r.through,
          "first period loss", r.loss if r.loss else "none")


if __name__ == "__main__":
    main()
