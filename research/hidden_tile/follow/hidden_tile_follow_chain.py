"""Trace two-entry read-modify-writes on an unedited Rule 30 trajectory."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.hidden_tile.follow.hidden_tile_follow_certificate import Gate, witness
from research.hidden_tile.follow.hidden_tile_follow_computed import install


class Event(NamedTuple):
    ray: int
    stored: int
    read: int
    gate: Gate
    address: int
    entries: tuple[int, int]
    old: int
    new: int

    @property
    def done(self):
        return self.read + self.gate.d


def find(words, j, stored, low):
    """Choose the first gate with zero net address change.

    This search reads only the eastern cells. The address itself, the
    target and every more western cell can vary without affecting find.
    """
    change = 0
    for t in range(stored + 1, len(words)):
        change ^= int(bool((words[t-1] >> (j+1-low)) & 3))
        if not change:
            east = (words[t] >> (j+1-low)) & 131071
            gate = witness(east, 18)
            if gate:
                return t, gate
    return None


def trace(row, ray, start, length, through, backend="auto"):
    """Report a prefix within the time budget. The schedule is an observation."""
    if start < 0 or through < start or length < 1:
        raise ValueError("require 0 <= start <= through and a positive length")
    low = ray-length
    probes = [(t, t+low, length+18) for t in range(start, through+1)]
    name, windows = sample(row, probes, backend)
    words = [int(s[::-1], 2) for s in windows]

    def bit(t, j):
        return (words[t] >> (j-low)) & 1

    events = []
    stored = 0
    for j in range(ray, low, -1):
        found = find(words, j, stored, low)
        if not found:
            break
        read, gate = found
        done = read + gate.d
        if done >= len(words):
            break
        address = bit(read, j)
        entries = (bit(read, j+1+gate.u) ^ gate.s, bit(read, j+1+gate.v) ^ gate.t)
        old, new = bit(read, j-1), bit(done, j-1)
        if address != bit(stored, j) or entries[0] == entries[1] or new != old ^ entries[address]:
            raise AssertionError("invalid reread or update")
        events.append(Event(j, start+stored, start+read, gate, address, entries, old, new))
        stored = done
    return name, events


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="X,Y,B,C as four adjacent bits")
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--through", type=int, default=1000)
    args = parser.parse_args()
    if len(args.bits) != 4 or set(args.bits) - {"0", "1"}:
        parser.error("four bits required")
    row = install(1, *map(int, args.bits))
    backend, events = trace(row, 1768, 91, args.steps, args.through)
    print(backend, len(events), "writes")
    print("ray  stored  read   done   addr  entries  old  new")
    for z in events:
        print(f"{z.ray:4} {z.stored:6} {z.read:5} {z.done:6} {z.address:5}"
              f" {z.entries[0]:6}{z.entries[1]} {z.old:5} {z.new:4}")


if __name__ == "__main__":
    main()
