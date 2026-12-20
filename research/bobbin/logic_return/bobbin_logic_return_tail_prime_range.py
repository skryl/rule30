"""Six-position command trigger. Counts 0..11 travel through one fixed field."""

from argparse import ArgumentParser

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_trigger import (
    REGISTER, _active, _pass, append_fields,
)
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

RAW = 0x6A534F39A50D323D4A7C228386244D92A4D28C04
WIDTH = 162
PRELUDE = (
    "012120200002020122212121201212002122121212220212121222021220"
    "121212122121202000122001220002020122212122001212201220"
)
PIVOT = 140
FRONT = "000212"
BACK = "201010000"
TRIGGER_WIDTH = 450
TRIGGER_TICKS = 306


def append_trigger(builder):
    """Append exactly Weight.Range.Twelve.device.load before any continuation."""
    append_fields(builder, FRONT, 7)
    builder.append(RAW, WIDTH, PRELUDE[::-1])
    append_fields(builder, BACK, 9)


def local():
    """Recheck the single toggled ray and every open-edge transport."""
    clock = tuple(map(int, prime.Q*13))
    _, a = prime._feed(WIDTH, RAW, clock[:PIVOT])
    _, b = prime._feed(WIDTH, RAW, clock[:PIVOT+12])
    if a ^ b != 8:
        raise ValueError("single-ray condition")
    cost, start = _pass(FRONT, REGISTER[0])
    if cost != 7 or not start.startswith(prime.PATTERNS[0]):
        raise ValueError("entry")
    for i in range(12):
        signal = _active(RAW, WIDTH, prime.Q*i+prime.PATTERNS[0])
        required = PRELUDE+prime.Q*i
        if not signal.startswith(required):
            raise ValueError(("active field", i))
        pulses, endpoint = _pass(BACK, signal[len(required):])
        if pulses != 9 or not endpoint.startswith(REGISTER[i == 0]):
            raise ValueError(("exit", i))


def replay(i, suffix="", backend="auto"):
    """Read the outgoing count, marker and arbitrary suffix on an ordinary orbit."""
    if not 0 <= i < 12 or set(suffix)-set("01"):
        raise ValueError("expected a count in 0..11 and a binary payload")
    builder = _Compiler()
    builder.append(HEAD[0], 16, "")
    append_fields(builder, "0000"*i, 2*i)
    append_trigger(builder)
    ray, tick = builder.width, builder.depth
    if suffix:
        builder.append(int(suffix[::-1], 2), len(suffix), "")
    row = Row(f"{builder.word:0{builder.width}b}", 1-builder.width)
    windows = [(tick+t, tick+t-ray+1, 2) for t in range(12*12)]
    if suffix:
        windows.insert(0, (tick, tick-ray-len(suffix)+1, len(suffix)))
    engine, cells = sample(row, windows, backend)
    trits = "".join("2" if x == "1" else y for x, y in cells[-12*12:])
    count = 0
    while trits.startswith(prime.Q):
        count += 1
        trits = trits[len(prime.Q):]
    state = next((b for b, r in enumerate(REGISTER) if trits.startswith(r)), None)
    return engine, count, state, cells[0][::-1] if suffix else ""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    local()
    payload = "1011001101110011"
    for i in range(12):
        engine, count, marker, rec = replay(i, payload, args.backend)
        if (count, marker, rec) != (i, int(i == 0), payload):
            raise RuntimeError((i, count, marker, rec))
        print(f"{engine}   in={i:2}   out={count:2}   zero={marker}   suffix={rec}")


if __name__ == "__main__":
    main()
