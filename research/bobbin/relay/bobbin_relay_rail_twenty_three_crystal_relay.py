"""Generate both carry relays without evaluating a sum or carry at boot."""
from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal_digit import entrance
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow_aligned import Q
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

RELAY = "2020212022"[::-1] + "0222221020202022121202221"[::-1]
ISOLATE = "121212121021222102020002"[::-1] + "2121212102210221202020212002212121210212"[::-1]
PRIOR = "200212212000002020212221200020201222"
LABELS = ("12202122", "200212200020", "20020201222", "202121212")
BRIDGE = field("11010000")


def _word(n: int, width: int) -> str:
    return f"{n:0{width}b}"[::-1]


def prewind(history: str, bits: str) -> str:
    """Bit-parallel time-axis version of unscan(history, bits)[1].

    Temporal trits use bitplanes u = (trit != 0), v = (trit == 2).
    An inverse ray performs cumulative XOR in u with the incoming bit.
    """
    n = len(history)
    if not n or not bits:
        return bits
    u = int(history.replace("2", "1"), 2)
    v = int(history.translate(str.maketrans("12", "01")), 2)
    mask = (1 << n) - 1
    digits = []
    for bit in bits:
        parity = u
        step = 1
        while step < n:
            parity ^= parity << step
            step *= 2
        w = (parity & mask) ^ (mask if bit == "1" else 0)
        digits.append("1" if w >> (n-1) else "0")
        u, v = w | v, w
    return "".join(digits)


def _receiver(history: str, tail: str) -> str:
    body = BRIDGE + prewind(7*Q, tail)
    raw = _word(0x36, 8) + prewind("0", body)
    return prewind(history, raw)


def isolate(a: int, b: int, c: int, *, tail="") -> str:
    """Six incoming pulses. Three independent raw inputs at 0, 2 and 5."""
    x = (0xfe25715563cc3 << 9) | a | (b << 2) | (c << 5)
    return entrance(6) + _word(x, 61) + _receiver(ISOLATE, tail)


def relay(a: int, b: int, tail: str) -> str:
    """Incoming M control. Two independent raw inputs at 1 and 6."""
    x = 0x4da7a0ac52cac | (a << 1) | (b << 6)
    return _word(x, 51) + _receiver(RELAY, tail)


def dual(a: int, b: int, tail="") -> str:
    """Deliver both result bits in one Pair marker after 96 ticks."""
    x = 0xf7d5ba4443554c | (a << 4) | (b << 5)
    return _word(x, 56) + prewind(PRIOR, field("010000") + prewind(5*Q, tail))


def toggle(e: int, tail="") -> str:
    """Bare control in this gate's own frame. Feed a raw Pair marker."""
    word = 0x68ae14f1c4 | (e << 1)
    history = "012120122020202020202020"
    return _word(word, 42) + prewind(history, field("010000") + prewind(5*Q, tail))


def pair(a: int, b: int, c: int, *, tail="", backend="auto", control=None):
    """Measure two raw cells, surviving continuation and full Pair signal."""
    stock = tail if control is None else toggle(control, tail)
    row = board(_word(HEAD[c], 16) + dual(a, b, stock))
    t0, ray = (96, 162) if control is None else (180, 294)
    windows = [(41, 41-16-55, 1)]
    if control is not None:
        windows.append((98, 98-161, 1))
    if tail:
        windows.append((t0, t0-ray-len(tail)+1, len(tail)))
    windows += [(t, t-ray+1, 2) for t in range(t0, t0+12)]
    engine, data = sample(row, windows, backend)
    signal = "".join(str(min(2, int(bits, 2))) for bits in data[-12:])
    high = data[-10][0] if control is None else data[1]
    return engine, data[0], high, data[-13][::-1] if tail else "", signal


def board(bits: str) -> Row:
    return Row(bits[::-1], 1-len(bits))

def cuts(count: int, shield: bool):
    """Yield start times and ray indices, including the exit."""
    t, n = 0, 16
    for _ in range(count):
        yield t, n
        k = 10+t//12 if shield else 0
        t += 120+108*k
        n += 189+168*k
    yield t, n


def install(a: str, b: str, carry: int = 0, *, shield=False, tail="") -> Row:
    """Plain composition prewinds later commands through previous ones.

    With shielding, each initial block depends only on its own input pair.
    Shield costs grow exponentially. Only use small shielded examples.
    """
    if carry not in (0, 1) or not a or len(binary(a)) != len(binary(b)):
        raise ValueError("expected two nonempty equal-length words and one carry bit")
    stock = binary(tail)
    positions = list(cuts(len(a), shield))
    for (t, _), x, y in zip(reversed(positions[:-1]), a, b, strict=True):
        if shield:
            k = 10+t//12
            stock = field("0")*(12*k) + prewind(Q*(9*k), stock)
        stock = relay(int(x), int(y), stock)
    return board(_word(HEAD[carry], 16)+stock)


def read(row: Row, count: int, *, shield=False, backend="auto", flip=None):
    """Return raw sum and carry strings, both in increasing digit order."""
    windows = []
    for t, n in list(cuts(count, shield))[:-1]:
        windows += [(t+10, t+10-n-r, 1) for r in (6, 8)]
    engine, results = sample(row, windows, backend, flip=flip)
    return engine, "".join(results[::2]), "".join(results[1::2])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x")
    parser.add_argument("y")
    parser.add_argument("--carry", type=int, choices=[0, 1], default=0)
    parser.add_argument("--shield", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.shield and len(args.x) > 3:
        parser.error("the exponential shield demo is limited to three bits")
    row = install(args.x, args.y, args.carry, shield=args.shield)
    engine, sums, carries = read(row, len(args.x), shield=args.shield, backend=args.backend)
    answer = carries[-1]+sums[::-1]
    if int(answer, 2) != int(args.x, 2)+int(args.y, 2)+args.carry:
        raise RuntimeError("physical sum mismatch")
    print(engine, "cells", len(row.data), "answer", answer)
    print("carry cells in time order", carries)


if __name__ == "__main__":
    main()
