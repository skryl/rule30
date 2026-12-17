"""Two independent counters time a permanently guarded Rule 30 station."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.trim.compass_trim import EXAMPLE, LETTER, level
from research.motor.landing.motor_landing import INVERSE
from research.general.orbits import orbits
from research.quick_library.steer.quick_library_steer import EAST, WEST_TAIL, bits, strip
from research.general.rule30.rule30 import Row, binary


ALARM = "0"*64 + "1"


def close_at(m):
    return 137*(m+1)


def arrive(n):
    return 137*(n+1)+64


def span(capacity):
    return 31+42*close_at(capacity)


def tape(n, m):
    """Three right copies and a blank triple between fields."""
    left = "".join(LETTER[int(i)] for i in level(0, n))
    right = "".join(LETTER[int(i)] for i in level(1, m))
    return left+"000"+right*3


@lru_cache(maxsize=64)
def _west(m):
    """Solve for the shield from a blank right-hand side."""
    ticks = close_at(m)
    raw = strip(-41*ticks, 41*ticks) + bits(EAST, 32)
    pad = -len(raw) % 8
    data = bytearray(int(raw[::-1]+"0"*pad, 2).to_bytes((len(raw)+pad)//8, "big"))
    for _ in range(ticks):
        right = 0
        for i, byte in enumerate(data):
            data[i] = right = INVERSE[byte | ((right & 3) << 8)]
    return bits(int.from_bytes(data, "big") >> pad, len(raw))+"0"*ticks


def low(capacity, m):
    return strip(0, span(capacity)-span(m))+_west(m)


def high(capacity, n):
    return "0"*(arrive(n)-1)+"1"+"0"*(arrive(capacity)-arrive(n))


def encode(capacity, n, m):
    if not 0 <= n <= capacity or not 0 <= m <= capacity:
        raise ValueError("both levels must be within capacity")
    return Row(low(capacity, m)+high(capacity, n), -span(capacity), WEST_TAIL)


def decode(data):
    """Only the number of triples in each field is needed on this family."""
    data = binary(data)
    split = next(i for i in range(0, len(data), 3) if data[i:i+3] == "000")
    left, right = split//3, (len(data)-split-3)//9
    return (left.bit_length()-1)//2, (right.bit_length()-1)//2


def reader(data):
    """The correctness theorem assumes a lifted tape."""
    n, m = decode(data)
    return encode(n+m, n, m)


def source(data, generations):
    """Run each ordinary command in the literal cyclic tag table."""
    from collections import deque
    q = deque(data)
    phase = 0
    for k in range(generations):
        for _ in range(len(q)):
            bit = q.popleft()
            if bit == "1":
                if phase == 2:
                    return k
                q.extend(EXAMPLE.rules[phase])
            phase = (phase+1) % 3
    return None


TIME = "0"*77+"110"


@dataclass(frozen=True)
class Result:
    backend: str
    width: int
    generation: int | None
    spatial: int | None
    temporal: int | None
    first_high: int
    signature: str
    through: int


def inspect(row, capacity, *, backend="auto"):
    """Run both literal tests on every tick before checking the source."""
    through = arrive(capacity)+600
    runner, words = orbits.sample(row, [(t, -64, 65) for t in range(through+1)],
                                   backend)
    trace = "".join(w[-1] for w in words)
    spatial = words.index(ALARM) if ALARM in words else None
    time = trace.find(TIME)
    temporal = time+len(TIME)-1 if time >= 0 else None
    leading = trace.index("1")
    return runner, spatial, temporal, leading, trace[leading:leading+3], through


def replay(n, m, capacity=None, *, backend="auto", wake=None):
    if capacity is None:
        capacity = n+m
    row = encode(capacity, n, m)
    if wake is not None:
        row = Row(row.data[:span(capacity)+arrive(n)+1]+binary(wake),
                  row.start, row.left, "10100")
    runner, spatial, temporal, leading, signature, through = inspect(
        row, capacity, backend=backend)
    data = tape(n, m)
    assert decode(data) == (n, m)
    generation = source(data, capacity+4)
    if generation is not None:
        assert spatial == 137*generation+64
        assert temporal == spatial+2
        assert (leading, signature) == (spatial, "110")
    else:
        assert spatial is temporal is None
        assert (leading, signature) == (close_at(m), "111")
    checks = {}
    for k in range(min(n, m)+1):
        word = _west(m-k) + "0"*(arrive(n-k)-1)+"1"
        checks[137*k, -span(m-k), len(word)] = word
    if generation is None:
        for k in range((through-close_at(m))//11+1):
            checks[close_at(m)+11*k, -31+k, 32] = bits(EAST, 32)
    keys = sorted(checks)
    _, values = orbits.sample(row, keys, backend)
    for key, value in zip(keys, values):
        assert checks[key] == value, key
    return Result(runner, len(row.data), generation, spatial, temporal,
                  leading, signature, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.n, args.m, args.capacity, backend=args.backend))
