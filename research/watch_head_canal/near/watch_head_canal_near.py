"""Compare the same site-2 oscillator on Cable and the Watch counter program."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.watch_beat.double_relay_watch_beat import decode, first_break
from research.double_relay.watch_column.double_relay_watch_column import index, install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.oscillator.watch_head_canal_oscillator import KEY, assemble, pin, release


def saved(T):
    return 143*((2*T+2)//3)


def near_pin(T):
    return 29+13*index(T)


def deadline(T):
    return T+54+26*index(T)


def cable(word, u=4, T=120):
    """Crop the unmodified period-143 padding and keep a literal sender."""
    if u < 1 or word < 0:
        raise ValueError("use a positive contact time and nonnegative bit string")
    packed, pulse = assemble(word, u, T, 0)
    offset = saved(T)
    # The physical interval from +9 to the easternmost one is sufficient.
    # The Lean encoder additionally pads to a fixed capacity.
    data = f"{packed >> (offset+9):b}"[::-1]
    row = Row(data, 9, LEFT)
    edge = 9+len(data)
    assert all(row[i] == (packed >> (offset+i)) & 1 for i in range(-offset, edge))
    assert near_pin(T)+offset == pin(T)
    assert deadline(T)+2*offset == release(T)
    return row, pulse


@dataclass(frozen=True)
class Trial:
    backend: str
    head: int
    received: int
    pin: int
    triple: int | None
    lost: int | None
    echo: int | None
    recovered_release: int | None
    compared_ticks: int


def replay(word, u=4, T=120, *, flip=None, backend="auto", extra=22):
    """Toy physical emitter. The unrestricted-size Tide proof uses a real tap."""
    if u % 4 or extra < 1 or (flip is not None and not u <= flip <= T):
        raise ValueError("check contact alignment, extra ticks and flip time")
    row, head = cable(word, u, T)
    pin_at = near_pin(T)
    end = deadline(T)+extra
    change = None if flip is None else (flip, pin_at+T-flip)
    windows = [(t, -2, 6) for t in range(end+1)]
    windows.insert(T+1, (T, pin_at-17, 18))
    engine, bands = sample(row, windows, backend, flip=change)
    gate = bands.pop(T+1)
    assert int(gate[:-1][::-1], 2) == KEY
    received = int(gate[-1]) ^ int(flip == T)
    assert received == head ^ int(flip is not None)
    column = "".join(band[4] for band in bands)
    lost = first_break(column)
    triple = next((t for t, band in enumerate(bands) if band[3:] == "000"), None)
    echo = next((t for t, band in enumerate(bands) if band[:4] == "0011"), None)
    assert lost == (deadline(T) if received else None)
    assert triple == (lost-1 if received else None)
    assert echo == (lost+1 if received else None)
    assert column.find("00") == (lost-1 if received else -1)
    recovered = None if lost is None else decode(lost)[1]+14
    assert recovered is None or recovered == T
    # Use the other program only as a cross-check after receiving the signal.
    ticks = lost+1 if lost is not None else end+1
    counters = install(1-received, T-14).row
    _, reference = sample(counters, [(t, 2, 1) for t in range(ticks)], backend)
    assert column[:ticks] == "".join(reference)
    return Trial(engine, head, received, pin_at, triple, lost, echo, recovered, ticks)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", type=lambda s: int(s, 0), nargs="?", default=0x583d)
    p.add_argument("--flip", type=int)
    p.add_argument("--release", dest="T", type=int, default=120)
    p.add_argument("--backend", default="auto")
    print(replay(**vars(p.parse_args())))
