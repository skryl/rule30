"""Read a live Fanout tap and its temporal word through a stationary alarm."""
from functools import lru_cache
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet_anchor_fork.double_relay_bobbin_track_quiet_anchor_fork import Fork
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.beacon.watch_head_beacon import clock, key, recover


def data(word, n):
    """Match Vane.data, with the last tap at index 2*n."""
    c = clock(len(binary(word)))
    if n < 0:
        raise ValueError("negative launch time")
    shift = 2*n-c.taps[-1]
    return c.seeds[word] << shift if shift >= 0 else c.seeds[word] >> -shift


@lru_cache(maxsize=8)
def common(u, n, d):
    """Build the entire western rail with the highest input fixed low."""
    spec = Fork(data(u+"0", n), n, d)
    row = spec.cone()
    return Row(row.data[:spec.east(0)-row.start], row.start)


def board(word, n, d):
    host = common(binary(word)[:-1], n, d)
    return Row(host.data+format(data(word, n), f"0{2*n+1}b")[::-1], host.start)


class Trace(NamedTuple):
    pin: int
    launch: tuple
    read: str
    carry: int
    first: int | None
    edits: tuple


def replay(word, cycles=2, d=3, backend="auto", edits=None):
    """Sample every high-tap update, then the two-site detector on all ticks."""
    if cycles < 1:
        raise ValueError("need a positive cycle count for serial recovery")
    c = clock(len(binary(word)))
    n = cycles*c.period+1
    f = Fork(data(word, n), n, d)
    row = board(word, n, d)
    pin = f.split+n
    windows = [(t, pin-t-2, 3) for t in range(n)]+[(n, f.split, 1)]
    _, seen = sample(row, windows, backend)
    out = "".join(x[-1] for x in seen)
    for t, triple in enumerate(seen[:-1]):
        if triple[1] != "0" or int(out[t+1]) != int(triple[0]) ^ int(triple[2]):
            raise AssertionError("bad guard or XOR handoff")
    half = c.period//2
    for s in range(n+2-half):
        if c.decode_left(recover(out[s:s+half]), s) != word:
            raise AssertionError("wrong temporal word")
    q = int(key(word, False))
    if q != int(out[-1]) or row[pin] != int(word[-1]):
        raise AssertionError("wrong initial or final position")
    _, got = first(row, "01", f.due+64, backend)
    if got != (f.due if q else None):
        raise AssertionError("ordinary verdict")
    results = []
    for t in (range(n+1) if edits is None else edits):
        if not 0 <= t <= n:
            raise ValueError("intervention must occur on the incoming track")
        flip = t, pin-t
        _, trace = sample(row, windows, backend, flip=flip)
        expected = out[:t+1]+out[t+1:].translate(str.maketrans("01", "10"))
        if "".join(x[-1] for x in trace) != expected:
            raise AssertionError("bad high-tap intervention")
        _, changed = first(row, "01", f.due+64, backend, flip=flip)
        if changed != (None if q else f.due):
            raise AssertionError("intervention verdict")
        results.append(changed)
    return Trace(pin, (n, f.split), out, int(seen[n-1][0]), got, tuple(results))


def east(word, n, d, t, backend="auto"):
    """Recover the original input on the east at a whole block return."""
    c = clock(len(binary(word)))
    if t < 0 or 2*n < c.taps[-1] or t % (1 << c.width):
        raise ValueError("insufficient time margin or not a full block return")
    f = Fork(data(word, n), n, d)
    row = board(word, n, d)
    v = f.split+n-c.taps[-1]+t
    _, samples = sample(row, [(t, v+j, 1) for j in c.taps], backend)
    return "".join(samples)


if __name__ == "__main__":
    for w in ("010", "011"):
        print(w, replay(w, edits=(0, 7, 16, 17)))
    print("11 returns east at tick 16384", east("11", 17, 3, 16384))
