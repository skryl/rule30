"""Bring both inputs from the eastern Lamp memory into the programmable register."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.branches.branch import restore
from research.drum.east_lamp.drum_east_lamp import INITIAL, PRIME, SCRIPT, TURN
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_logic.drum_pitch_logic import NAND, check, script, tables
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row

# At turn 316 of the Lamp slot replace its final routing commands.
ENDING = (378890, 58697, 42227, 327344, 390094, 55335, 240318, 201233,
          116663, 291401, 490292, 360976, 389732) + (TURN,)*3 + tables()[0][15]
TRANSFER = PRIME + SCRIPT[:316] + ENDING
TERMINAL = (0x176a4e449, 0x2686b2449, 0x60281a449, 0x8ec132449)
BRIDGE = 19160
RESTART = (TURN, TURN) + tuple(q for op in (9, 10, 17, 8, 2, 13, 7) for q in tables()[0][op])
PAUSE = tuple(q for op in (6, 9, 10, 4, 7) for q in tables()[0][op])
LAMP = (3596, -1657)


@lru_cache(maxsize=8)
def control(suffix):
    """Invert the ordinary 13-tick turns and one 9-tick clock change."""
    west = strip(suffix)
    for i, q in enumerate((BRIDGE,) + TRANSFER[::-1]):
        ticks, width = (9, 16) if i == 0 else (13, 19)
        target = west + f"{_evolve(q, ticks):0{2*ticks}b}"[::-1]
        full = restore(ticks, target, (0,))
        if int(full[len(west):][::-1], 2) != q:
            raise AssertionError("bad command inverse")
        west = full[:len(west)+width]
    return west


def launch(suffix, u, right, wait):
    """The two data cells are the only input-dependent part of the row."""
    if not isinstance(u, int) or u not in range(4):
        raise ValueError("need a two-bit input")
    if not isinstance(wait, int) or wait < 0:
        raise ValueError("expected a nonnegative pause count")
    a, b = divmod(u, 2)
    west = control(RESTART + PAUSE*wait + suffix)
    packet = INITIAL ^ (a << 221) ^ ((1-b) << 231)
    return Row(west + f"{packet:0710b}"[::-1], -12-len(west), "0", right)


def install(size, program, u, right="0", *, wait=0):
    return launch(script(size, program), u, right, wait)


def upstream(u, flip, wait):
    """Raw samples through the first block on the caller's control strip."""
    a, b = divmod(u, 2)
    received = u ^ (2 if flip else 0)
    before = [((0, 209, 1), str(a)), ((0, 219, 1), str(b)),
              ((3510, -1621, 1), str(a)), ((*LAMP, 1), str(a)),
              ((7280, -3372, 36), f"{TERMINAL[received]:036b}"[::-1]),
              ((7280, -3388, 16), f"{BRIDGE:016b}"[::-1])]
    before.extend(((13*i, -31-6*i, 19), f"{q:019b}"[::-1])
                  for i, q in enumerate(TRANSFER))
    before.extend(((7289+13*i, -3398-6*i, 19), f"{q:019b}"[::-1])
                  for i, q in enumerate(RESTART + PAUSE*wait))
    block = 195+5*wait
    for k in range(188, block):
        before.append(((39*k, -18*k-1, 1), "0"))
        if k % 5 in (2, 4):
            before.append(((39*k+8, -18*k-1, 1), "0"))
    return before


def replay(size, program, u, backend="auto", right="0", *, flip=False, wait=0):
    """Use one light cone from the two initial cells through all later writes."""
    program = tuple(tuple(f) for f in program)
    row = install(size, program, u, right, wait=wait)
    block = 195+5*wait
    return check(row, size, program, u ^ (2 if flip else 0), backend,
                 start=(39*block, -18*block), upstream=upstream(u, flip, wait),
                 upstream_flip=LAMP if flip else None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--flip", action="store_true", help="diagnostic change at the eastern lamp")
    parser.add_argument("--slots", type=int, default=2)
    parser.add_argument("--wait", type=int, default=0, help="quiet five-block groups before reading")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    if args.slots < 0 or args.wait < 0:
        parser.error("expected nonnegative slot and pause counts")
    for data in range(4):
        name, trace = replay(2, [NAND]*args.slots, data, args.backend, flip=args.flip, wait=args.wait)
        print(name, f"east {data:02b}", " -> ".join(f"{v:02b}" for v in trace))
