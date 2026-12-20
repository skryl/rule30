"""Generate a 31-position sensor by repeating a 17-letter raw field.

Each column of the field is selected at a single reference tick.
The compiler rewinds it before execution. The same field handles all
31 counts. This experiment does not prove a family for arbitrary widths.
"""

from argparse import ArgumentParser
from functools import cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_trigger as trigger
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

POSITIONS = (0, 4, 8, 12, 14, 18, 19, 24, 27, 30, 31, 34, 38, 43, 47, 53,
             56, 59, 68, 72, 77, 84, 91, 97, 101, 111, 117, 127, 136, 145, 155)
SHIFT, FIRST = 10, 8
FRONT, POST = "3"*64 + "000212", "201010000"
WORD = "AABABBABABAABBAAB"
SEED = "1111001000011111001010010110"
PIECES = {
    8: {"A": "11001010010110", "B": "1100101100"},
    2: {"A": "10100100101100", "B": "1010010110"},
}
TRIGGER_WIDTH = 5294
TRIGGER_TICKS = 3558


def pivot(word):
    """A preserves the temporal phase and B advances it by six ticks."""
    raw, phase = [SEED], 8
    for letter in word:
        raw.append(PIECES[phase][letter])
        if letter == "B":
            phase = (phase+6) % 12
    return "".join(raw)


@cache
def field():
    """Construct the active cells and their common outgoing preamble."""
    raw = pivot(WORD*9 + "AABA")
    history = prime.Q*155 + prime.Q[:8]
    builder = _Compiler()
    builder.append(0, 0, history[::-1])
    builder.append(int(raw[::-1], 2), len(raw), "")
    out, result = prime._feed(len(raw), builder.word, tuple(map(int, history)))
    _, later = prime._feed(len(raw), result, tuple(map(int, prime.Q[8:]+prime.Q[:8])))
    if result != int(raw[::-1], 2) or result ^ later != 8:
        raise ValueError("expected exactly ray 3 to toggle at the reference cut")
    return builder.word, len(raw), "".join(map(str, out[:1446]))


def append_trigger(builder):
    trigger.append_fields(builder, FRONT, 167)
    bits, width, prelude = field()
    builder.append(bits, width, prelude[::-1])
    trigger.append_fields(builder, POST, 9)


def response(slot):
    if not 0 <= slot < len(POSITIONS):
        raise ValueError("invalid slot")
    return (FIRST, 1) if slot == 0 else (POSITIONS[slot-1]+SHIFT, 0)


def local():
    """Check each used input with an arbitrary legal continuation."""
    bits, width, prelude = field()
    ticks, marker = trigger._pass(FRONT, trigger.REGISTER[0])
    if ticks != 167:
        raise ValueError("front")
    for slot, i in enumerate(POSITIONS):
        signal = trigger._active(bits, width, prime.Q*i + marker)
        if not signal.startswith(prelude):
            raise ValueError(("preamble", slot))
        pulses, label = trigger._pass(POST, signal[len(prelude):])
        count, bit = response(slot)
        if pulses != 9+count or not label.startswith(trigger.REGISTER[bit]):
            raise ValueError(("endpoint", slot))


def replay(slot, suffix="", backend="auto"):
    """Sample the carry, count and preserved raw payload after a forward run."""
    response(slot)
    if set(suffix)-set("01"):
        raise ValueError("expected binary payload")
    i = POSITIONS[slot]
    b = _Compiler()
    b.append(HEAD[0], 16, "")
    trigger.append_fields(b, "0000"*i, 2*i)
    append_trigger(b)
    ray, tick = b.width, b.depth
    if suffix:
        b.append(int(suffix[::-1], 2), len(suffix), "")
    row = Row(f"{b.word:0{b.width}b}", 1-b.width)
    size = 12*(POSITIONS[-1]+SHIFT+1)
    windows = [(tick+t, tick+t-ray+1, 2) for t in range(size)]
    if suffix:
        windows.insert(0, (tick, tick-ray-len(suffix)+1, len(suffix)))
    engine, cells = sample(row, windows, backend)
    trits = "".join("2" if x == "1" else y for x, y in cells[-size:])
    count = 0
    while trits.startswith(prime.Q):
        count += 1
        trits = trits[12:]
    bit = next((i for i, r in enumerate(trigger.REGISTER) if trits.startswith(r)), None)
    return engine, count, bit, cells[0][::-1] if suffix else ""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    local()
    suffix = "1100101011000100"
    for slot, i in enumerate(POSITIONS):
        engine, count, bit, data = replay(slot, suffix, args.backend)
        if ((count, bit), data) != (response(slot), suffix):
            raise RuntimeError((i, count, bit, data))
        print(f"{engine}  slot={slot:2}  in={i:3}  out={count:3}  carry={bit}")


if __name__ == "__main__":
    main()
