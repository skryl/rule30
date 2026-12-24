"""Literal replay for the five-sweep phase and vote-train gate."""

from __future__ import annotations

import argparse

from .bobbin_logic_return_cycler_twin_pulse_scan import replay

IMAGE = (
    "1112211113311330100312211",
    "1112221111331133010031211",
    "111223333400400031112121",
    "11331113310031222211",
    "1112111133330001003122211",
)
LEFT = (
    "1111331331334340001102000011000330003",
    "1112222111331331111000031111211141",
    "1114113311331114333000330003",
    "33113434313312110003343114111122211",
    "111224343111000111141110033111100031",
)
RIGHT = (
    "11133334004214001403111211141",
    "1112233334004214114333100033003",
    "331114010000331140040003111",
    "331134340400311122211141111211",
    "111211331134340400311122211141",
)
INK = ("331111331110002322033003300103111", "1141343110004111000330003")
PUSH = ("1111331133414313310012111000111033431", "111333340041100033300111100033203")

Pair = tuple[int, int]
State = tuple[int, str]
TABLE = str.maketrans({str(i): v for i, v in enumerate(IMAGE)})
EXITS = ((1, ""), (1, "2"))


def gate(x: Pair, body: str) -> str:
    a, b = x
    if min(a, b) < 0:
        raise ValueError("expected two nonnegative counts")
    return body.translate(TABLE) + INK[0]*a + INK[1]*b + PUSH[0]*a + PUSH[1]*b


def release(exits: tuple[State, State]) -> str:
    (q, u), (r, v) = exits
    return ("".join(LEFT[int(d)] for d in u) + "".join(RIGHT[int(d)] for d in v)
            + PUSH[0]*((q - 1) % 5) + PUSH[1]*((r - 1) % 5))


def stack(pairs: list[Pair], exits: tuple[State, State] = EXITS) -> str:
    body = release(exits)
    for pair in reversed(pairs):
        body = gate(pair, body)
    return body


def literal(word: str, phase: int = 1) -> str:
    return ("".join("0"*int(d) + "1" + "0"*(4-int(d)) for d in word)
            + "0"*phase)


def checkpoints(pairs: list[Pair], exits: tuple[State, State] = EXITS):
    """Compare the queue with predicted frames after the run has started."""
    bits = literal(stack(pairs, exits))
    count = 0
    for row in replay(bits, 5 * (len(pairs)+1)):
        if row.sweep % 5:
            continue
        i = row.sweep // 5
        if i <= len(pairs):
            expected = ((1 + count) % 5, stack(pairs[i:], exits) + "3"*(4 * count))
        if (row.rear, row.labels) != expected:
            raise AssertionError(f"unexpected state at sweep {row.sweep}")
        yield row, count if i <= len(pairs) else None
        if i > len(pairs):
            return
        if row.rear not in (1, 4):
            raise ValueError("the selected count must have residue 0 or 3")
        side = int(row.rear == 4)
        if i < len(pairs):
            count = pairs[i][side]
        else:
            expected = exits[side]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="+", type=int)
    args = parser.parse_args()
    if len(args.counts) % 2:
        parser.error("supply whole pairs")
    pairs = list(zip(args.counts[::2], args.counts[1::2]))
    print("initial bits", len(literal(stack(pairs))))
    print("sweep commands rear highs count")
    for row, count in checkpoints(pairs):
        print(row.sweep, row.commands, row.rear, len(row.labels), count)


if __name__ == "__main__":
    main()
