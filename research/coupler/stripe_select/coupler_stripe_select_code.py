"""A short addressed program with variable delays and raw history checks."""

from argparse import ArgumentParser
from functools import lru_cache

from research.coupler.stripe_select.coupler_stripe_select import block, word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=1)
def lookup():
    """Undo a byte from its requested value and the two earlier neighbors."""
    table = bytearray()
    for n in range(1024):
        y = n & 768
        for k in reversed(range(8)):
            y |= (((n >> k) ^ ((y >> (k+1)) | (y >> (k+2)))) & 1) << k
        table.append(y & 255)
    return table


def inverse(z, width, ticks):
    data = bytearray(z.to_bytes((width+7)//8, "big"))
    table = lookup()
    for _ in range(ticks):
        lead = 0
        for i, old in enumerate(data):
            data[i] = v = table[lead | old]
            lead = (v & 3) << 8
    return int.from_bytes(data, "big")


def prepare(program):
    """Each entry has (delay, P, Q, forward_new). The starting bit is absent."""
    if not program:
        raise ValueError("empty program")
    length = z = 0
    for d, p, q, new in reversed(program):
        if d <= 0 or d % 64 or new not in (0, 1):
            raise ValueError("bad delay or mode")
        v = block((p, q), new)
        # The top block alone has idle period dividing 64.
        z = inverse(z | (v << length), length+11, d)
        if z >> length != v:
            raise AssertionError("block failed to restore")
        length += 2*d
    return word(z, length)


def replay(program, b, backend="auto", history=False):
    tape = prepare(program)
    if b not in (0, 1):
        raise ValueError("binary address required")
    x = Row(tape+str(b)+"1")
    # At each handoff read all previously written cells in the east-moving frame.
    windows, time, j = [], 0, len(tape)
    for d, *_ in program:
        j -= 2*d
        windows.append((time, j+time, 11))
        time += d
        windows.append((time, j+time, len(tape)+2-j if history else 7))
    engine, samples = sample(x, windows, backend)
    time, j, snapshots = 0, len(tape), {}
    for idx, (d, p, q, new) in enumerate(program):
        j -= 2*d
        before, after = samples[2*idx:2*idx+2]
        if before != word(block((p, q), new), 11):
            raise AssertionError("unread record lost")
        a, c = p^b, q^(1-b)
        answer = (p if b else q)^new
        if after[:7] != f"{answer}1{a}{a}0{c}{c}":
            raise AssertionError("wrong address or record")
        if history:
            for pos, saved in snapshots.items():
                if after[pos-j:pos-j+7] != saved:
                    raise AssertionError(("an earlier record changed", pos))
        snapshots[j] = after[:7]
        b = int(after[0])
        time += d
    return engine, time, tuple(snapshots.values())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--address", type=int, choices=[0, 1], default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    program = [(64, 1, 0, 1), (19264, 1, 1, 1)]
    engine, time, data = replay(program, args.address, args.backend, True)
    print(f"{engine}  tick {time}  prior {data[0]}  current {data[1]}")


if __name__ == "__main__":
    main()
