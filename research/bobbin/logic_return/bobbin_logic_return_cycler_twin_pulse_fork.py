"""Literal queue replay for the common input of two five-rule branches."""

from __future__ import annotations

import argparse

from .bobbin_logic_return_cycler_twin_pulse_reload import State, literal
from .bobbin_logic_return_cycler_twin_pulse_scan import replay

LEFT = (
    "0000222110001410220421100201100141000200011",
    "0003311101110412031443112122104000111104003",
    "0003311101104121414403114311222041031",
    "1140000133103141241241141003200011121120003",
    "11000343414120314311222044222000011100300",
)
RIGHT = (
    "00033111010442143103203100010022100",
    "000331110110442143103203100040010",
    "0001110031243420111431432203",
    "331400423123310001000022100",
    "00033111004421431032031000100022100",
)
JOINT = (
    "110003311031124111434003101110000100022100",
    "1100001000022211001022240111",
    "110000331103411143400310111000040010",
    "110003311013411143400310020",
    "0003311100443110212431000244000111104003",
)


def code(table: tuple[str, ...], labels: str) -> str:
    return "".join(table[int(d)] for d in labels)


def shifts(i: int, j: int) -> str:
    return "3" * ((j - i) % 5)


def prepare(q: int, target: State) -> str:
    rear, labels = target
    payload = "".join(shifts(4, int(d)) + "0" + shifts(int(d), 4) for d in labels)
    return shifts(q, 4) + payload + shifts(4, rear)


def link(q: int) -> str:
    prefix = shifts(q, 1)
    return prefix + "1111" + "3" * (6 - len(prefix))


def train(k: int) -> str:
    if k < 0:
        raise ValueError("expected a nonnegative count")
    period = "".join(link(q) for q in (1, 2, 3, 4, 0))
    return period * (k // 5) + period[:10 * (k % 5)]


def source(arms: tuple[str, str], k: int, bit: bool) -> str:
    left = code(LEFT, prepare(1, (1, arms[0])))
    right = code(RIGHT, prepare(3, (1, arms[1])))
    bank = code(JOINT, train(k))
    return literal(left + right + bank, 0) + ("0000" + str(int(bit))) * 2 + "0"


def verify(arms: tuple[str, str], k: int, bit: bool):
    bits = source(arms, k, bit)
    rows = list(replay(bits, 8))
    q = 3 if bit else 1
    chosen = arms[bit]
    expected = ((q, prepare(q, (1, chosen)) + train(k)),
                ((1 + k) % 5, chosen + "3" * (4 * k)))
    observed = tuple((row.rear, row.labels) for row in rows[7:9])
    if expected != observed:
        raise AssertionError(f"expected {expected}, got {observed}")
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("--left", default="01234")
    parser.add_argument("--right", default="43210")
    args = parser.parse_args()
    arms = (args.left, args.right)
    print("bit sweep commands rear labels")
    for bit in (False, True):
        row = verify(arms, args.count, bit)[-1]
        print(int(bit), row.sweep, row.commands, row.rear, row.labels)


if __name__ == "__main__":
    main()
