"""One westbound input for the same stationary 00111 alarm."""
from research.copper_guard.carrier.copper_guard_carrier import listen
from research.general.rule30.rule30 import Row, binary


def arm(distance, word):
    if distance < 2 or not binary(word):
        raise ValueError("a gap of at least two and a nonempty word are required")
    left = "10" if distance % 2 == 0 else "01"
    return Row("10"+"0"*(2*distance)+word, -distance-2, left, "0")


if __name__ == "__main__":
    for distance in (2, 11, 128, 1025):
        for bit in "01":
            x = arm(distance, bit+"110001101111")
            mode, _, hits = listen(x, distance+80)
            print(mode, distance, bit, hits)
