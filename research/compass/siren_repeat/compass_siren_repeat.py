"""One calibrated moving cell, repeatedly sampled on a small Rule 30 board.

This is a direct replay of the local readout lemma. The arbitrary marked
tag system and its authenticated visit schedule are proved separately.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass.siren.compass_siren import FLAG, lower_word
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample

P = Board(0).P
WORDS = ("0000", "1000", FLAG)


def choose(calibration):
    """d and d+2 must both report ordinary data high."""
    if (len(calibration) != 34 or set(calibration) - {"0", "1"}
            or any(a == b for a, b in zip(calibration, calibration[16:]))):
        raise ValueError("need 34 samples with antiperiod 16")
    d = next(i for i in range(32) if calibration[i] == calibration[i+2] == "1")
    e = next(i for i in range(32) if calibration[i] == calibration[(i-4) % 32] == "1")
    return e, d


def opening(start, stride, skip, period, phase):
    """First sample index on the requested phase on or after skip."""
    if period < 1 or period % 2 == 0 or min(start, skip) < 0:
        raise ValueError("need an odd period and nonnegative start and skip")
    if stride < 1 or stride & (stride-1):
        raise ValueError("expected a power of two")
    return skip + ((phase-start)*pow(stride, -1, period)-skip) % period


@dataclass(frozen=True)
class Replay:
    backend: str
    guard: int
    delay: int
    ray: int
    count: int
    checks: dict
    readings: dict


def replay(count=143, backend="auto"):
    """Sample the same relative ray repeatedly after four separate launches.

    All windows belong to one unmodified lower-board history. Its four
    launch dates are panel states, not consecutive visits of a tag program.
    """
    if count < 1:
        raise ValueError("need a positive number of samples")
    # Calibrate from a blank header on the small panel, independently of
    # any of the three payloads. Integer evolution uses the moving frame.
    width = 96
    x = 3 << width
    k = (evolve(x, 1+16*P) & ((1 << (width-2))-1)).bit_length()-1
    if k < 0:
        raise ValueError("no exposed ray")
    ray = k-width
    e, d = choose("".join(str(evolve(x, 1+P*(5+i)) >> k & 1) for i in range(34)))
    words = ("", *WORDS)
    times = {w: [1+P*(launch(0, w)+d+32*i) for i in range(count)] for w in words}
    guard = {w: [1+P*(launch(0, w)+e+32*(i+1)) for i in range(count)] for w in words}
    ticks = sorted({t for table in (times, guard) for dates in table.values() for t in dates})
    if backend == "frame":
        saved, prev = {}, 0
        for t in ticks:
            x = evolve(x, t-prev)
            saved[t] = str(x >> k & 1)
            prev = t
        mode = "frame"
    else:
        mode, bits = sample(lower_word(), [(t, t+ray, 1) for t in ticks], backend)
        saved = dict(zip(ticks, bits, strict=True))
    checks = {w: "".join(saved[t] for t in guard[w]) for w in words}
    readings = {w: "".join(saved[t] for t in times[w]) for w in words}
    if checks[""] != "1"*count or checks[FLAG] != "0"*count:
        raise AssertionError("empty launch and flag not separated")
    if any(readings[w] != str(int(w != FLAG))*count for w in WORDS):
        raise AssertionError("wrong repeated raw tap value")
    return Replay(mode, e, d, ray, count, checks, readings)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--period", type=int, default=143)
    cli.add_argument("--skip", type=int, default=2)
    cli.add_argument("--phase", type=int, default=0)
    args = cli.parse_args()
    if not 1 <= args.period <= 4095 or args.period % 2 == 0 or not 0 <= args.skip <= 4096:
        cli.error("use odd period 1..4095 and skip 0..4096 for the small replay")
    count = args.skip+2*args.period+1
    result = replay(count, "frame" if count > 512 else "auto")
    print(f"{result.backend}, moving site x = t {result.ray:+d}, delays = {result.guard}, {result.delay} strobes")
    for w, bits in result.readings.items():
        base = 1+P*launch(0, w)
        first = base+P*(result.guard+32)
        second = base+P*result.delay
        i = opening(first, P*32, args.skip, args.period, args.phase)
        j = opening(second, P*32, args.skip+args.period+1, args.period, args.phase)
        a, b = first+P*32*i, second+P*32*j
        pair = result.checks[w][i]+bits[j]
        print(f"{w or 'none'}  ticks {a} and {b}  phase {a % args.period}"
              f"  raw bits {pair}  {'flag' if pair == '00' else 'quiet'}")


if __name__ == "__main__":
    main()
