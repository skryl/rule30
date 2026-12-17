"""Eight live admissions, four direct taps, and a same-site echo after 24 ticks."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

FIRST = 145846892760386
CELL_COUNT = 50
COMMAND = 98856
TICKS = 10
WIDTH = 18
DELTA = TICKS-WIDTH
LIMIT = (1 << CELL_COUNT)-1


def transition(packet, mask, east=0):
    """All four possible two-cell eastern continuations are used by the audit."""
    x = (((east << CELL_COUNT) | packet) << WIDTH) | (COMMAND+mask)
    return _evolve(x, TICKS) & LIMIT


@lru_cache(maxsize=1)
def dictionary():
    """Derive the local readout by closing under both physical commands."""
    values = {FIRST: 0}
    stack = [FIRST]
    while stack:
        packet = stack.pop()
        for m in range(2):
            target = transition(packet, m)
            for east in (1, 2, 3):
                if transition(packet, m, east) != target:
                    raise AssertionError("eastern dependence")
            fresh = (packet & 1) ^ m
            successor = ((values[packet] << 1) | fresh) & 255
            if target & 1 != fresh:
                raise AssertionError("pin")
            if target in values:
                if values[target] != successor:
                    raise AssertionError("ambiguous local memory")
            else:
                values[target] = successor
                stack.append(target)
    if len(values) != 488:
        raise AssertionError("unexpected packet count")
    return values


def decode(packet):
    """Read a single 50-cell sample. Return eight bits oldest first."""
    return f"{dictionary()[packet]:08b}"


def tables():
    """Rebuild the exact three packed Lean constants from the two commands."""
    values = dictionary()
    lower = sorted(p for p in values if p % 2 == 0)
    indices = {v: j for j, v in enumerate(lower)}

    def join(size, words):
        return sum(v << (size*j) for j, v in enumerate(words))

    return {
        "packedWords": join(49, (p >> 1 for p in lower)),
        "packedHistory": join(7, (values[p] >> 1 for p in lower)),
        "packedEdges": join(8, (indices[transition(p+b, 0) & ~1]
                                for p in lower for b in range(2))),
    }


def board(initial, masks, *, right="0", backend="auto"):
    if initial not in (0, 1):
        raise ValueError("initial pin must be zero or one")
    high = 0
    for m in binary(masks):
        high = _evolve((high << WIDTH) | (COMMAND+int(m)), TICKS)
    west = preload(word(high, WIDTH*len(masks)), TICKS*len(masks), (0,), backend) if masks else ""
    return Row(west+word(FIRST+initial, CELL_COUNT), -len(west), right=right)


@dataclass(frozen=True)
class Trace:
    backend: str
    packets: tuple
    pins: str
    stored: tuple
    same_site: str
    nearby: str


def replay(initial, masks, *, flip=None, right="0", backend="auto"):
    """Run a single raw cone. flip is a diagnostic after sampling a pin."""
    n = len(masks)
    if flip is not None and flip not in range(n):
        raise ValueError("flip must be a packet number before the last turn")
    edit = None if flip is None else (TICKS*flip, DELTA*flip)
    row = board(initial, masks, right=right, backend=backend)
    requests = []
    for k in range(n+1):
        t, j = TICKS*k, DELTA*k
        requests.append((t, j, CELL_COUNT))
        if k < n:
            requests.append((t, j-WIDTH, WIDTH))
        if t+24 <= TICKS*n:
            requests.append((t+24, j, 1))
        if t+33 <= TICKS*n:
            requests.append((t+33, j-2, 1))
    requests.sort()
    name, data = sample(row, requests, backend=backend, flip=edit)
    samples = dict(zip(requests, data))
    pins, packets, slots, echoes, nearby = "", [], [], "", ""
    expected = initial
    for k in range(n+1):
        t, j = TICKS*k, DELTA*k
        packet = int(samples[t, j, CELL_COUNT][::-1], 2)
        if packet != expected+FIRST and k == 0:
            raise AssertionError("initial packet")
        raw = packet & 1
        if raw != expected:
            raise AssertionError(("admission", k, raw, expected))
        letters = decode(packet)
        if letters != (pins+str(raw)).zfill(8)[-8:]:
            raise AssertionError(("memory", k, letters))
        taps = tuple((packet >> s & 1) ^ (s == 19) for s in (19, 14, 2, 0))
        if taps != tuple(map(int, letters[-4:])):
            raise AssertionError(("taps", k))
        packets.append(packet)
        slots.append(letters)
        held = raw ^ (flip == k)
        pins += str(held)
        if k < n:
            if samples[t, j-WIDTH, WIDTH] != word(COMMAND+int(masks[k]), WIDTH):
                raise AssertionError(("control", k))
            expected = held ^ int(masks[k])
        if t+24 <= TICKS*n:
            echoes += samples[t+24, j, 1]
        if t+33 <= TICKS*n:
            nearby += samples[t+33, j-2, 1]
    if not pins.startswith(echoes) or not pins.startswith(nearby):
        raise AssertionError("reread at 24 or 33 ticks")
    return Trace(name, tuple(packets), pins, tuple(slots), echoes, nearby)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("masks", nargs="?", default="0110100111010010100")
    p.add_argument("--initial", type=int, choices=(0, 1), default=0)
    p.add_argument("--flip", type=int, help="after this sample, invert the pin")
    args = p.parse_args()
    trace = replay(args.initial, args.masks, flip=args.flip)
    print(f"{trace.backend}, {TICKS*len(args.masks)} ticks")
    print("tick  site  eight slots  held same site +24  nearby +33")
    for k, slots in enumerate(trace.stored):
        same = trace.same_site[k:k+1] or "-"
        near = trace.nearby[k:k+1] or "-"
        print(f"{TICKS*k:4} {DELTA*k:5}     {slots}    {trace.pins[k]}"
              f"              {same}           {near}")


if __name__ == "__main__":
    main()
