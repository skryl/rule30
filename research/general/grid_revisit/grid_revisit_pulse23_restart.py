"""A generated zero bit starts another unbounded signed pulse count.

Each string in the program is a sequence of +, - and . operations followed
by a physical zero test. The next string begins with the test result. The
ordinary dates are exponential. We check the corresponding moving prefixes
with one exact inverse retiming and an orbit_fast forward pass. An optional
diagnostic changes a single raw contact and replays its unmodified suffix.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_count import load
from research.bobbin.relay.bobbin_relay_rail_twin_opposed import _retime
from research.general.grid_revisit.grid_revisit_pulse23 import HEADER, OPS, PULSE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CORE = 0x2AB0F21E98BF855E2AA1563D37A61D49ECCD9FEFB7
CHARGE = "212" + PULSE
BRIDGE = 486
MARKS = {"102", "121", "212"}


@dataclass(frozen=True)
class Port:
    ray: int
    depth: int
    limit: int


@dataclass(frozen=True)
class Report:
    count: int
    marker: str
    zero: int


def layout(pin: int, blocks: tuple[str, ...]) -> tuple[Row, tuple[Port, ...]]:
    """No branch is evaluated by the installer."""
    if pin not in (0, 1) or not blocks or set("".join(blocks)) - OPS.keys():
        raise ValueError("expected a binary input and nonempty list of +.- blocks")
    ray, depth = 80, 0
    ports, pieces = [], []
    for block in blocks:
        for op in block:
            width, bits, charge = OPS[op]
            pieces.append((width, bits, charge))
            ray += width
            depth += len(charge)
        ports.append(Port(ray, depth, 1 + block.count("+")))
        pieces.extend(((10, BRIDGE, "2"), (167, CORE, CHARGE)))
        ray += 177
        depth += 27
    raw, end = 0, 0
    for width, bits, fee in reversed(pieces):
        raw = bits | ((load(fee, raw) % (1 << end)) << width)
        end += width
    raw = (raw << 80) | HEADER | (pin << 79)
    return Row(f"{raw:0{ray}b}", 1 - ray), tuple(ports)


def _read(raw, width, ports, depth, backend):
    high = max(p.depth + 23 * p.limit + 3 for p in ports)
    launch = Row(f"{_retime(raw, width, high - depth):0{width}b}", 1 - width)
    asks = []
    for j, p in enumerate(ports):
        t = high - p.depth - 1
        asks.append((t, t - p.ray - 8, 1, j, -1))
        for i in range(23 * p.limit + 3):
            asks.append((t - i, t - i + 1 - p.ray, 2, j, i))
    asks.sort()
    engine, words = sample(launch, [a[:3] for a in asks], backend)
    trits = [[""] * (23 * p.limit + 3) for p in ports]
    pins = [None] * len(ports)
    for (_, _, _, j, i), word in zip(asks, words):
        if i < 0:
            pins[j] = int(word)
        else:
            trits[j][i] = "2" if word[0] == "1" else word[1]
    results = []
    for stream, wire in zip(trits, pins):
        text = "".join(stream)
        k = 0
        while text.startswith(PULSE, 23 * k):
            k += 1
        marker = text[23 * k:23 * k + 3]
        if marker not in MARKS:
            raise ValueError("no certified end marker, check for an illegal decrement")
        results.append(Report(k, marker, wire))
    return engine, tuple(results)


def replay(pin: int, blocks: tuple[str, ...], *, flip=None, backend="auto"):
    """Read all unedited reports, optionally changing a contact after sampling."""
    if flip is not None and not 0 <= flip < len(blocks) - 1:
        raise ValueError("the changed contact must have a later block")
    row, ports = layout(pin, blocks)
    raw, width = int(row.data, 2), len(row.data)
    stop = len(ports) if flip is None else flip + 1
    engine, reports = _read(raw, width, ports[:stop], 0, backend)
    if flip is not None:
        p = ports[flip]
        launch = _retime(raw, width, p.depth + 1) ^ (1 << (p.ray + 8))
        _, tail = _read(launch, width, ports[stop:], p.depth + 1, backend)
        reports += tail
    for j, block in enumerate(blocks):
        # Check the source theorem's precondition after all physical samples.
        balance = pin if not j else reports[j-1].zero ^ int(j-1 == flip)
        for op in block:
            balance += (op == "+") - (op == "-")
            if balance < 0:
                raise ValueError(f"illegal decrement in block {j}")
    return engine, reports


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pin", type=int, default=1)
    parser.add_argument("--blocks", default="+-?+++..---?++-??")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    blocks = tuple(args.blocks.split("?"))
    engine, reports = replay(args.pin, blocks, flip=args.flip, backend=args.backend)
    print(f"backend={engine}  pin={args.pin}  flip={args.flip}")
    for j, (block, report) in enumerate(zip(blocks, reports)):
        print(j, block or "(empty)", report)


if __name__ == "__main__":
    main()
