"""A trit-packet program that rings a fixed eight-site alarm every 17 ticks."""
import argparse
from functools import cache

from research.general.packets.relay import machines, packed

TRIT = machines()["trit"]
LINK = "110100100010001011111"
PATTERN = "00101011"


def temporal_columns():
    """Control and low-input responses at sites zero and one, then propagate left."""
    a, b = 99007, 64640
    seen, cells = {}, []
    while (a, b) not in seen:
        seen[a, b] = len(cells)
        cells.append(str(a & 1))
        a, b = ((a >> 1) | ((a & 1) << 16)) ^ (a | b), a
    cut = seen[a, b]
    assert (cut, len(cells) - cut) == (296, 816)
    return "".join(cells[:cut]), "".join(cells[cut:])


@cache
def byte_table():
    table = []
    for state in range(4):
        transitions = []
        for char in range(256):
            a, b = state & 1, state >> 1
            bits = 0
            for j in range(8):
                a, b = ((char >> j) & 1) ^ (a | b), a
                bits |= a << j
            transitions.append((bits, a + 2*b))
        table.append(transitions)
    return table


def previous(y, state):
    """Solve for a left half-line from its next row and two boundary bits."""
    z = bytearray(len(y))
    table = byte_table()
    for i, char in enumerate(y):
        z[i], state = table[state][char]
    return z


def left(ticks, size):
    """Controller cells, nearest first. Its only parameter is the duration."""
    first, repeat = temporal_columns()
    size = (size + 7) // 8 * 8
    cells = (first + repeat * (size // 816 + 1))[:size]
    y = packed(cells).to_bytes(size//8, "little")
    mask = (1 << size) - 1
    for c in reversed(LINK):
        z = int.from_bytes(previous(y, int(c)), "little")
        y = ((2*z+int(c)) & mask).to_bytes(size//8, "little")
    for r in reversed(range(ticks)):
        y = previous(y, (0xe659b0 >> (2*(r % 12))) & 3)
    return format(int.from_bytes(y, "little"), f"0{size}b")[::-1]


def replay(commands, start, accept, periods, full=False):
    # The short final classifier depends on the acceptance set alone.
    classifier = TRIT.programs()[tuple(int(i in accept) for i in range(3))]
    program = tuple(commands) + classifier
    ticks = 216*len(program)
    launch = ticks+21
    end = launch + 17*periods
    extent = 296 + 144*len(LINK) + 143*ticks
    # A finite check only uses the controller sites inside the alarm's light cone.
    width = end+7-ticks
    controller = left(ticks, max(extent+816 if full else 0, width))
    if full:
        assert controller[extent:extent+816] == temporal_columns()[1]
    material = "".join(TRIT.packet(c) for c in reversed(program)) + TRIT.states[start]
    x = packed(controller[:width][::-1] + material)
    hits = []
    for t in range(end + 1):
        if (x >> (end-t)) & 255 == packed(PATTERN):
            hits.append(t)
        x ^= (x >> 1) | (x >> 2)
    state = start
    for cmd in commands:
        state = TRIT.act(cmd, state)
    expected = list(range(launch, end+1, 17)) if state in accept else []
    assert hits == expected, (hits, expected)
    return {"input_state": start, "final_state": state, "classifier": classifier,
            "patch_length": extent + len(material), "last_tick": end, "hits": hits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="*", choices=list(TRIT.commands))
    parser.add_argument("--initial", type=int, choices=range(3))
    parser.add_argument("--accept", type=int, nargs="*", choices=range(3), default=[1])
    parser.add_argument("--periods", type=int, default=4)
    parser.add_argument("--full", action="store_true", help="build the entire controller")
    args = parser.parse_args()
    if args.periods < 0:
        parser.error("periods must be nonnegative")
    for state in range(3) if args.initial is None else [args.initial]:
        print(replay(args.commands, state, args.accept, args.periods, args.full))


if __name__ == "__main__":
    main()
