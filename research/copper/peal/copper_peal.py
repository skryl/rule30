"""The fixed forty-command regenerator for Track.Latch."""
from research.moving_reel.station.moving_reel_station import WORDS, replay, step

HIGH = {0, 10, 20, 34}


def state(j):
    return "001" if j % 40 in HIGH else ("110" if j % 40 == 39 else "010")


def command(j):
    """Map the four values arriving after the raw fourteen-tick gate."""
    expected = step(state(j-1))
    return "".join(str(WORDS.index(state(j))) if b == expected else "0" for b in WORDS)


def pins(a, b, c):
    return f"{a}{b}{1-c}"


def trace(a, b, c, n=40):
    return replay(pins(a, b, c), tuple(command(j) for j in range(n)))


if __name__ == "__main__":
    print(trace(1, 1, 1))
