"""Read an original binary tape and an elapsed period count from one finite row."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_ribbon.compass_bell_crest_ribbon import LEFT, anchor, bit, cap, layout, source
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def board(w):
    """Start the alternating right tail at the end of the raw archive."""
    xs = [bit(47+j) for j in range(cap(len(binary(w))+2)-9)]
    for i, (a, b) in enumerate(layout(w)):
        xs[anchor(i)+12-9] = a
        xs[anchor(i)+13-9] = b
    return Row("".join(xs)+f"{176:08b}"[::-1]+w, 9, LEFT, "10")


def radius(length, k):
    return 703+287*length+1430*k


def _pull(pair, byte):
    out = 0
    for i in reversed(range(8)):
        val = ((byte >> i) & 1) ^ int(bool(pair))
        out |= val << i
        pair = ((pair << 1) | val) & 3
    return out


_PULL = tuple(bytes(_pull(p, byte) for byte in range(256)) for p in range(4))


def sweep(x, r):
    """Apply x[i-1] = y[i] XOR (x[i] OR x[i+1]), eight sites at a time."""
    if r < 5 or (x >> (r-4)) & 31 not in (10, 21):
        return None
    out = bytearray(((x >> 1) & ((1 << r)-1)).to_bytes((r+7)//8, "little"))
    pair = 0
    for i in reversed(range(len(out))):
        out[i] = v = _PULL[pair][out[i]]
        pair = v & 3
    return int.from_bytes(out, "little") & ((1 << (r-4))-1)


def sense(x, r):
    for start in range(0, r+1, 143):
        for j, wall, fresh in ((start+20, 124, (120, 122, 126)), (start+123, 144, (176,))):
            if j+7 > r:
                return None
            v = (x >> j) & 255
            if v != wall:
                return v in fresh
    return None


def recover(window):
    """Only this observation is supplied. No time, input or size hint."""
    r = len(binary(window))//2
    if len(window) != 2*r+1:
        raise ValueError("centered odd-length window required")
    x = int(window[r:][::-1], 2)
    k = 0
    while True:
        initial = sense(x, r)
        if initial is None:
            return None
        if initial:
            for n in range((r-703)//287+1):
                j = cap(n+2)
                if (x >> j) & 255 == 176:
                    if n == 0:
                        return "", k
                    data = (x >> (j+8)) & ((1 << n)-1)
                    return f"{data:0{n}b}"[::-1], k
            return None
        for _ in range(286):
            x = sweep(x, r)
            if x is None:
                return None
            r -= 5
        k += 1


@dataclass(frozen=True)
class Result:
    backend: str
    tape: str
    patch: int
    periods: int
    radius: int
    recovered: tuple[str, int]
    first_mark: int | None
    sign: int | None
    alarm: int | None


def replay(w, k, backend="auto"):
    if k < 0:
        raise ValueError("negative period count")
    row = board(w)
    tick = 286*k
    r = radius(len(w), k)
    through = max(tick, 286*(len(w)+1)+40)
    windows = [(t, -2, 20) for t in range(through+1)]
    windows.insert(tick, (tick, -r, 2*r+1))
    mode, rows = sample(row, windows, backend)
    observation = rows.pop(tick)
    answer = recover(observation)
    sign = next((t for t, bits in enumerate(rows) if bits[15:] == "11101"), None)
    alarm = next((t for t, bits in enumerate(rows) if bits[:4] == "0011"), None)
    if sign is not None and sign <= tick:
        raise ValueError("checkpoint after the first report")
    if answer != (w, k):
        raise AssertionError(("read", answer, w, k))
    for short in (0, 200, r//2, r-1):
        if recover(observation[r-short:r+short+1]) not in (None, answer):
            raise AssertionError(("unsound short read", short))
    mark, _ = source(w, len(w)+2)
    if sign != (None if mark is None else 11+286*(mark//3)):
        raise AssertionError(("upper detector", mark, sign))
    if alarm != (None if sign is None else sign+29):
        raise AssertionError(("lower detector", alarm, sign))
    return Result(mode, w, len(row.data), k, r, answer, mark, sign, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="000010")
    parser.add_argument("--periods", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.tape, args.periods, args.backend))
