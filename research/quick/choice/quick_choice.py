"""Replay programmable startup, both detector streams and recurring copies."""

import argparse


BASE = (2713, 1119906, 3971737, 4167321, 1967081, 2165353, 4232505, 4724025,
        1183209, 15931042, 232937, 8755251, 597161, 2364729, 496953, 1)
BEACON = ((4, 13, 7276), (5, 5, 28))
PORT = ((7, 11, 212), (6, 5, 3))
POSITION = (15, 8)


def route(w, a, b, suffix):
    return 0x920f632 | (w << 8) | (a << 23) | (b << 25) | (suffix << 57)


def program(g, a, b, suffix):
    return (BASE[g] << 1) | (a << 14) | (b << 15) | (suffix << 77)


def bits(x, start, length):
    return (x >> start) & ((1 << length)-1)


def fires(x, origin, detector):
    start, length, pattern = detector
    return bits(x, origin+start, length) == pattern


def replay(right, w, startup, rounds, operation=None):
    horizon = startup+8*rounds
    origin = horizon+16
    background = (0, 0, 1, 0, 0, 1, 1)
    x = (right << (origin+1)) | sum(background[(-i) % 7] << (origin-i)
                                     for i in range(origin+1))
    beacons, ports, copies, pulses = [[], []], [[], []], [], []
    j = POSITION[w]
    for t in range(horizon+1):
        for u in (0, 1):
            if fires(x, origin, BEACON[u]):
                beacons[u].append(t)
                assert u == w
            if fires(x, origin, PORT[u]):
                ports[u].append(t)
                if t >= startup or operation is not None:
                    assert u == w
        if t >= startup:
            i, phase = divmod(t-startup, 8)
            current = x >> (origin+j+1)
            assert bits(x, origin+j, 1) == int(phase < 7)
            if t == startup:
                word = current
            assert current == word
            if phase == 0:
                assert word & 7 in (0, 3, 7)
                q, a, b, c = (word >> k & 1 for k in (0, 2, 3, 4))
                operand = int(not a and not b and c)
                if t == startup and operation is not None:
                    assert q == 1 and operand == operation
                if t > startup:
                    assert q == answer
                answer = 1-(q & operand)
                pulse = q & (a ^ (b | c))
                sending = bool(q and not a and (b or c))
                if t < horizon:
                    pulses.append(pulse)
                    if sending:
                        copies.append((i, b))
                if sending:
                    assert answer == b
            if phase == 4 and sending:
                assert (word >> 1) & 1 == b
            assert fires(x, origin, BEACON[w]) == bool(phase == 6 and pulse)
            assert fires(x, origin, PORT[w]) == bool(phase == 7 and not answer)
            word = ((word << 1) | int(phase < 7)) ^ (word | (word >> 1))
        x ^= (x >> 1) | (x >> 2)
        origin -= 1
    for i in range(rounds-16):
        assert any(i <= k < i+17 for k, _ in copies)
    for i in range(rounds-8):
        assert not all(pulses[i:i+9])
    if operation is not None:
        assert [t for t in ports[w] if t <= 44] == ([44] if operation else [])
    return {"chosen_origin": j, "beacons": beacons, "ports": ports, "copies": copies}


def selector(w, a, b, suffix, rounds):
    return replay(route(w, a, b, suffix), w, 37, rounds, a & b if w else a ^ b)


def gate(g, a, b, suffix, rounds):
    choice = g >> (a+2*b) & 1
    return replay(program(g, a, b, suffix), choice, 57, rounds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--route", nargs=3, type=int, metavar=("WEST", "A", "B"))
    group.add_argument("--gate", nargs=3, type=int, metavar=("G", "A", "B"))
    group.add_argument("--check", action="store_true")
    parser.add_argument("--suffix", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--rounds", type=int, default=32)
    args = parser.parse_args()
    if args.rounds < 17 or args.suffix < 0:
        parser.error("use at least 17 rounds and a nonnegative suffix")
    if args.check:
        for a in (0, 1):
            for b in (0, 1):
                for w in (0, 1):
                    selector(w, a, b, args.suffix, args.rounds)
                for g in range(16):
                    gate(g, a, b, args.suffix, args.rounds)
        print("Checked all 8 selector cases and all 64 programmed cases.")
        return
    k, a, b = args.gate or args.route or (1, 1, 1)
    if a not in (0, 1) or b not in (0, 1):
        parser.error("the data inputs must be bits")
    if args.gate:
        if not 0 <= k < 16:
            parser.error("use an opcode from 0 through 15")
        result = gate(k, a, b, args.suffix, args.rounds)
    else:
        if k not in (0, 1):
            parser.error("the selector must be a bit")
        result = selector(k, a, b, args.suffix, args.rounds)
    print("Chosen origin", result["chosen_origin"])
    print("West beacon ticks", result["beacons"][1])
    print("East beacon ticks", result["beacons"][0])
    print("Port ticks after startup", [t for t in result["ports"][int(result["chosen_origin"] == 8)]
                                         if t >= (57 if args.gate else 37)])
    print("Copies as (round, bit)", result["copies"])


if __name__ == "__main__":
    main()
