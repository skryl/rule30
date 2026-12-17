"""A two-state Tern recurrence with one-block positive feedback."""

from argparse import ArgumentParser

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


COMMANDS = (352301, 493586, 479800)
STATES = (1424, 212)
PACKETS = (178, 26)


def install(initial, blocks, left="0", right="0"):
    if initial not in (0, 1) or blocks < 1:
        raise ValueError("expected a pin bit and a positive duration")
    west = strip(COMMANDS*blocks)
    return Row(west + f"{STATES[initial]:011b}"[::-1], -3-len(west), left, right)


def replay(initial, blocks, backend="auto", left="0", right="0"):
    """One unedited run and one independent single-cell trial per block."""
    row = install(initial, blocks, left, right)
    pins = [(39*k, -1-18*k, 1) for k in range(blocks+1)]
    packets = [(39*k, -18*k, 8) for k in range(blocks+1)]
    lamps = [(39*k+8, -1-18*k, 1) for k in range(blocks)]
    fields = [(39*k+13, -25-18*k, 19) for k in range(blocks)]
    commands = [(13*m, -22-6*m, 19) for m in range(3*blocks)]
    windows = sorted(pins+packets+lamps+fields+commands)
    name, data = sample(row, windows, backend)
    got = {loc: int(bits[::-1], 2) for loc, bits in zip(windows, data)}
    for m, loc in enumerate(commands):
        if got[loc] != COMMANDS[m % 3]:
            raise AssertionError(("wrong command", m))
    pin = [got[loc] for loc in pins]
    lamp = [got[loc] for loc in lamps]
    changed = []
    for k, bit in enumerate(pin):
        if bit != initial ^ (k % 2) or got[packets[k]] != PACKETS[bit]:
            raise AssertionError(("incorrect phase or pin", k))
        if k == blocks:
            break
        if lamp[k] != pin[k+1] or got[fields[k]] != 127234:
            raise AssertionError(("incorrect feedback or command field", k))
        _, (value,) = sample(row, [pins[k+1]], backend, flip=lamps[k][:2])
        changed.append(int(value))
        if changed[-1] == pin[k+1]:
            raise AssertionError(("lamp edit lost", k))
    return name, pin, lamp, changed


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--pin", type=int, default=0, choices=(0, 1))
    cli.add_argument("--blocks", type=int, default=12)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    name, pin, lamp, revised = replay(args.pin, args.blocks, args.backend)
    print(name)
    print("block  phase  pin  lamp  next pin  with one lamp flip")
    for k in range(args.blocks):
        print(f"{k:5}  {4-2*pin[k]:5}  {pin[k]:3}  {lamp[k]:4}  {pin[k+1]:8}  {revised[k]:18}")
