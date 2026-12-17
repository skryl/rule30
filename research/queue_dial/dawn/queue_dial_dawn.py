"""Native replay of the exact local windows in Dawn, and its startup collision."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PATTERN = "00?11?00????1"
OFFSETS = (43, 39, 37, 40, 38, 13, 9, 5, 3, 6, 4, 47)


def matches(bits):
    return all(a == b or b == "?" for a, b in zip(bits, PATTERN, strict=True))


def sky(i):
    return int(i % 12 >= 6)


def periodic(i, high):
    """Local realization of a proven plateau, with fixed periodic continuations."""
    left = "".join(str(sky(i-1-k)) for k in range(12))
    right = "".join(str(sky(i+1+k)) for k in range(12))
    return Row(str(sky(i) ^ high), 0, left, right)


def frame(bits):
    return [bits[i] ^ (bits[(i+1) % 12] | bits[(i+2) % 12]) for i in range(12)]


def plateau(angle, high, duration=204, backend="auto"):
    mode, rows = sample(periodic(angle, high), [(t, t, 13) for t in range(duration)], backend)
    ring = [sky(angle+i) for i in range(12)]
    hits = []
    for t, row in enumerate(rows):
        expected = [ring[0] ^ high, *ring[1:], ring[0]]
        if list(map(int, row)) != expected or (row[0] != row[12]) != bool(high):
            raise AssertionError("local row disagrees with the finite reduction")
        if matches(row):
            hits.append(t)
        ring = frame(ring)
    if hits != (list(range(OFFSETS[angle % 12], duration, 68)) if high else []):
        raise AssertionError("seven-cell pattern failed")
    return mode, hits


def startup(backend="auto"):
    # Dawn.startBit reduces the reading to six ordinary ticks on this cone.
    # Any later cells are outside its dependence interval.
    x = Row("0"*11, 0, "111111000000")
    mode, (row,) = sample(x, [(6, 6-14, 13)], backend)
    if not matches(row):
        raise AssertionError("expected real hit before the receiver opens")
    return mode, row


if __name__ == "__main__":
    print("startup", *startup())
    for angle in range(12):
        mode, hits = plateau(angle, True)
        plateau(angle, False)
        print(mode, angle, hits)
