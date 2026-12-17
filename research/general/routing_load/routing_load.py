"""Start the nonlinear three-bit router with three independent raw cells."""
from argparse import ArgumentParser

from research.general.routing.routing import TRIPLE, Command


LOADER = Command(8, "0100110001000", "10234567")


def prepare(program, state):
    """Return a finite seed string. Input A starts at physical site 0."""
    if state not in range(8):
        raise ValueError("state must be a three-bit integer")
    a, b, d = format(state, "03b")
    commands = TRIPLE.prepend(LOADER, TRIPLE.compile(program))
    return commands + a + "0" + b + d + "100000"


def replay(program, state):
    """Yield each actual packet after the loader and all later commands."""
    raw = prepare(program, state)
    instructions = [LOADER] + [TRIPLE.commands[int(c)] for c in program]
    site = tick = 0
    top = 10 + sum(op.ticks for op in instructions)
    bits = int(raw, 2) << (top - 10)
    for op in instructions:
        state = int(op.image[state])
        site += op.shift
        tick += op.ticks
        for _ in range(op.ticks):
            bits = (bits >> 2) ^ ((bits >> 1) | bits)
        packet = format((bits >> (top - tick - site - 7)) & 127, "07b")
        if packet != TRIPLE.words[state]:
            raise AssertionError((tick, site, packet, state))
        yield tick, site, packet, state


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="010")
    parser.add_argument("--state", type=int, default=0)
    args = parser.parse_args()
    print("Initial seed", prepare(args.program, args.state))
    for t, j, word, out in replay(args.program, args.state):
        print(f"tick={t} site={j} packet={word} state={out:03b}")
