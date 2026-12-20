"""A countdown threshold drives a NAND program while an independent count rises."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse as nand
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import field
from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_toggle as toggle
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES, unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SHIELD = 0x36B1901E312F4E630E83C9C82ADB6F
COMMON = ("0000202012201220122012201222120021220121212002122021"
          "2121212121212121221200212212002120121212122202121212")


def minimum(length):
    """Least rising count with room for the whole finite program."""
    return (284+1599*length-14+127)//128


def receiver(k, b, operands):
    """Prepare a common receiver for either countdown result on turn k."""
    if k < 0:
        raise ValueError("expected a nonnegative threshold")
    payload = nand.prepare(0, operands).data[:-16][::-1]
    load = "0001" + field("0100") + unscan(Q*3, payload)
    plate = toggle.install(b).data[::-1][:31] + f"{SHIELD:0126b}"[::-1] + unscan(COMMON, load)
    return unscan(Q*(8*k), plate)


def install(h, j, k, b, operands, backend="auto"):
    if not 0 <= k <= h or j < minimum(len(operands)):
        raise ValueError("need 0 <= k <= h and enough room in the rising count")
    row = meet.install(h, j, backend)
    w = meet.width(h)
    raw = receiver(k, b, operands)
    data = row.data[:-(w+len(raw))] + raw[::-1] + row.data[-w:]
    return Row(data, row.start, row.left, row.right)


@dataclass(frozen=True)
class Execution:
    engine: str
    contact: int
    gate: int
    launch: int
    marker: int
    accumulators: str
    outer: tuple


def replay(h, j, k, b, operands, *, flip=False, backend="auto"):
    """Sample one raw orbit. An optional flip changes only the generated AND cell."""
    x = install(h, j, k, b, operands, backend)
    w, t = meet.width(h), 96*k
    gate = (t+40, t+40-w-30)
    windows = [(t, t-w-29, 1), (*gate, 1)]
    windows += [(u, u-w-156, 2) for u in range(t, t+107)]
    windows += [(u, u-w-222, 2) for u in range(t+140, t+152)]
    for i in range(len(operands)+1):
        u = t+182+1063*i
        windows.append((u, u-w-283-1599*i, 1))
    last_turn = (t+182+1063*len(operands))//96+1
    turns = sorted({0, k, last_turn})
    for i in turns:
        r = w+36+152*(j+i)
        windows += [(v, v-r+1, 2) for v in range(96*i, 96*i+12*(j+i)+11)]

    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, words = sample(x, [windows[i] for i in order], backend, flip=gate if flip else None)
    raw = [""]*len(words)
    for i, word in zip(order, words):
        raw[i] = word
    it = iter(raw)
    contact, result = int(next(it)), int(next(it))
    phase = meet._trits(next(it) for _ in range(107))
    if not phase.startswith(COMMON) or phase[104:] not in ("120", "201"):
        raise RuntimeError("receiver lost its common prefix or three-trit launch")
    launch = int(phase[104:] == "201")
    count, marker = toggle._read([next(it) for _ in range(12)])
    if count:
        raise RuntimeError("unexpected delay before the marker")
    states = "".join(next(it) for _ in range(len(operands)+1))
    outer = []
    for i in turns:
        history = meet._trits(next(it) for _ in range(12*(j+i)+11))
        if history != Q*(j+i)+TRACES[0]:
            raise RuntimeError(f"outer count changed on turn {i}")
        outer.append((i, j+i))
    return Execution(engine, contact, result, launch, marker, states, tuple(outer))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, help="initial countdown")
    parser.add_argument("k", type=int, help="threshold turn")
    parser.add_argument("b", type=int, choices=(0, 1), help="toggle at threshold")
    parser.add_argument("operands", help="binary NAND operands")
    parser.add_argument("--j", type=int, help="initial rising count, defaults to the least with room")
    parser.add_argument("--flip", action="store_true", help="flip the AND result after sampling")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.j is None:
        args.j = minimum(len(args.operands))
    result = replay(**vars(args))
    print("runner", result.engine)
    print("toggle", result.contact, "AND", result.gate, "launch", result.launch,
          "marker", f"M{result.marker}")
    print("accumulator cells", result.accumulators)
    print("rising counts by turn", result.outer)


if __name__ == "__main__":
    main()
