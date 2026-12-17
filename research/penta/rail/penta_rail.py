"""Direct wiring of a five-phase padded sweep. A second installation is external."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.penta.print.penta_print import PACKETS, block, install, move, origin


def frame(slot):
    w = block(int(slot)) if slot != "-" else "00000"
    return tuple((b, "01"[int(b) ^ 1]) for b in w)


def cable(pair, a):
    on, off = pair
    return move(a-1)+(off*2+"0"+on*2)*5+move(1-a)


def layout(payload, w):
    """Only copies and constants for a fixed payload. No test on a data cell."""
    return (cable(w[0], 0)+cable(w[1], 0)+w[1][1]*4+"1111"+
            cable(w[2], 0)+w[3][1]*2+"111111"+
            "".join(cable(w[4], a) for a in payload))


def weave(payload, frames):
    return "".join(layout(payload, w) for w in frames)


def taps(m, n):
    stride = 139+41*m
    count = 8+stride*n
    zero = origin(count)
    for i in range(n+1):
        j = 8+i*stride
        yield 196+39*j, zero-18*j, 8
        if i == n:
            break
        for offset in [8, 49, 98]+[147+41*q for q in range(m)]:
            for k in range(5):
                d = j+offset+5*k
                yield 203+39*d, zero-18*d, 1
                yield 204+39*d, zero-18*d-1, 1


def replay(payload, phase, frames, backend="auto"):
    """One orbit. Both wires are raw readings from the same launch."""
    m, n = len(payload), len(frames)
    x = install(move(phase+1)+weave(payload, frames), backend)
    mode, values = sample(x, taps(m, n), backend)
    it = iter(values)
    phases, result = [], []
    for i in range(n+1):
        phases.append(PACKETS.index(int(next(it)[::-1], 2)))
        if i == n:
            break
        for _ in range(3+m):
            bits = [(next(it), next(it)) for _ in range(5)]
            result.append(tuple((on, off) for off, on in bits))
    assert next(it, None) is None
    return mode, phases, result


def display(frames):
    symbols = {frame(c): c for c in "-01234"}
    return "".join(symbols[w] for w in frames)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload")
    parser.add_argument("phase", type=int, choices=range(5))
    parser.add_argument("slots", help="digits 0 through 4 and dash for blank")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    table = list(map(int, args.payload))
    name, states, outputs = replay(table, args.phase, list(map(frame, args.slots)), args.backend)
    code = weave(table, outputs)
    print(name, "phases", states)
    print("slot readings", display(outputs))
    print("commands for a new installation", len(code))
