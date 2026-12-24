"""Comparison-driven literal instructions, with the complete unread word recovered."""
from argparse import ArgumentParser
from research.coupler.stripe_bank.coupler_stripe_bank import FIRST, SECOND, position
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

THREE = ("01", "11", "11")  # (target, control) in increasing site order


def delay(width):
    if width == 2:
        return 2
    if width == 6:
        return 16
    return 6 << width


def layout(program, max_cells=2_000_000):
    """Start from the end. No logical evaluation enters this encoding."""
    if not program or any(len(binary(p)) != 2 for p in program):
        raise ValueError("nonempty program of target/control pairs required")
    word = program[-1]
    for p in reversed(program[:-1]):
        d = delay(len(word))
        if 2*d+len(word) > max_cells:
            raise OverflowError("literal program exceeds replay budget")
        word += "1"+"0"*(2*d-3)+p
    return word


def install(program, a, b, exponent=None, max_cells=2_000_000):
    word = layout(program, max_cells)
    d = len(word) if exponent is None else exponent
    if d < 2 or min(a, b) < 0:
        raise ValueError("positive spacing exponent of at least two and unsigned counts required")
    two = ((position(d, 2*a), FIRST), (position(d, 2*b+1), SECOND))
    start = 10-len(word)
    stop = max(j for j, _ in two)+32
    if stop-start > max_cells:
        raise OverflowError("count placement exceeds replay budget")
    if d < len(word) and not (d == 13 and tuple(program) == THREE):
        raise ValueError("unproved short stride for this program")
    row = list((word+"1").ljust(stop-start, "0"))
    for j, packet in two:
        row[j-start:j-start+32] = packet
    return Row("".join(row), start=start), d


def gate(pair, c):
    return str(int(pair[0]) ^ (c & int(pair[1])))+pair[1]


def read_seed(row, u, program, c, backend="auto"):
    """Sample only the word and subsequent westbound readouts."""
    schedule, windows = [], []
    t, i = u, 0
    for j, p in enumerate(program):
        body = layout(program[j:])
        short = (t, u-i+10-len(body), len(body))
        windows.append(short)
        schedule.append((short, body[:-2]+gate(p, c)))
        c = int(gate(p, c)[0])
        if j+1 < len(program):
            n = delay(len(layout(program[j+1:])))
            t += n
            i += n
    engine, views = sample(row, windows, backend)
    for (q, expected), seen in zip(schedule, views, strict=True):
        if expected != seen:
            raise AssertionError((q, expected, seen))
    return engine, [(q[0], q[1]+q[2]-2, v) for q, v in zip(windows, views, strict=True)]


def replay(program, a, b, exponent=None, backend="auto"):
    row, d = install(program, a, b, exponent)
    stride = 6 << d
    u = stride*(min(2*a, 2*b+1)+1)
    windows = [(t, t+11, 1) for t in range(u)]
    engine, taps = sample(row, windows, backend)
    if taps[:-1] != ["0"]*(u-1) or taps[-1] != "1":
        raise AssertionError("early or missing comparison")
    idle = [(t, t+row.start, 10-row.start) for t in range(0, u, stride)]
    _, words = sample(row, idle, backend)
    if words != [layout(program)]*len(idle):
        raise AssertionError("premature write")
    name, answers = read_seed(row, u, program, int(a <= b), backend)
    if name != engine:
        raise AssertionError("inconsistent replay engines")
    return engine, u-1, answers


def bare(word, c, behind, ticks, backend="auto"):
    """Observe an isolated transfer with arbitrary data on the eastern side."""
    width = len(binary(word))
    if (width < 2 or c not in (0, 1) or ticks < 2 or ticks % delay(width) != 0):
        raise ValueError("delay must restore the receiver")
    x = Row(word+"1"+"0"*(2*ticks-3)+str(c)+binary(behind), 10-width)
    engine, traces = sample(x, [(t, t+10-width, width+2) for t in range(ticks+1)], backend)
    right = int(behind[:1] or "0")
    if (any(v[-2:] != "10" for v in traces[:-2])
            or traces[-2][-2:] != f"{1-c}{c | right}"
            or traces[-1][:-2] != word[:-2]+gate(word[-2:], c)):
        raise AssertionError("transmission failed")
    return engine, traces


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", type=int, default=0)
    parser.add_argument("b", nargs="?", type=int, default=0)
    args = parser.parse_args()
    name, at, answers = replay(THREE, args.a, args.b, 13)
    print(f"{name}  first high at {at}")
    for tick, site, word in answers:
        print(f"tick {tick}  site {site}  value {word[-2]}  register {word}")


if __name__ == "__main__":
    main()
