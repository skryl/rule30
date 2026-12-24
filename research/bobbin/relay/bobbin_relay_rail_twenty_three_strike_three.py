"""Check all 128 triangular operations on three current operands in one layout."""
from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_pins import replay

INPUTS = tuple(f"{n:03b}" for n in range(8))


def operate(code: int, s: str) -> str:
    """Toggle X with a constant, Y with a function of X and Z with one of X,Y."""
    if not 0 <= code < 128 or s not in INPUTS:
        raise ValueError("expected a seven-bit gate and a three-bit word")
    x, y, _ = map(int, s)
    bits = [0, 1+x, 3+2*x+y]
    return "".join(str(int(b) ^ (code >> j & 1)) for b, j in zip(s, bits))


def instruction(before, after) -> int:
    """Recover the table by current input, then verify every transition."""
    pairs = dict(zip(before, after, strict=True))
    if len(before) != 8 or set(pairs) != set(INPUTS):
        raise AssertionError("missing current input")
    x = int(pairs["000"][0])
    y = [int(pairs[s][1]) for s in ("000", "100")]
    z = [int(pairs[s][2]) for s in INPUTS[::2]]
    code = sum(b << j for j, b in enumerate([x, *y, *z]))
    if any(operate(code, s) != v for s, v in pairs.items()):
        raise AssertionError("inconsistent instruction")
    return code


def scan(through=7993, backend="auto"):
    """For every t < through compare both data projections and single ticks."""
    if through < 1:
        raise ValueError("expected at least one transition")
    runs = [replay(0, s, through, backend) for s in INPUTS]
    if len({name for name, _ in runs}) != 1:
        raise AssertionError("backend changed")
    frames = list(zip(*(views for _, views in runs), strict=True))
    operations, projections = {}, {}
    for t, (arrive, depart) in enumerate(zip(frames, frames[1:])):
        projections.setdefault(instruction(INPUTS, arrive), t)
        operations.setdefault(instruction(arrive, depart), t)
    projections.setdefault(instruction(INPUTS, frames[-1]), through)
    return runs[0][0], operations, projections


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=7993)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, ticks, maps = scan(args.through, args.backend)
    print(f"{engine}, eight initial words, {args.through} transitions each")
    print(f"{len(ticks)} different one-tick operations, last new one at {max(ticks.values())}")
    print(f"{len(maps)} cumulative maps, last new one at {max(maps.values())}")
    print(f"Toffoli first single tick {ticks.get(64)}, first from start {maps.get(64)}")


if __name__ == "__main__":
    main()
