"""A saturating zero test that writes its decision into the next physical register."""

from argparse import ArgumentParser

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

REGISTER = ("20020201222", "200212200020")
HISTORY = prime.Q[::-1]
RAW = 0x1919512334B75B7C45E1248A68BA8
PRELUDE = "1212122012121212122012222120012121221212122222021221200212201220200212201220"
PAIR_RAW = 0xF8BA0585C613DA4980AC4DEEA44
TRIGGER_WIDTH = 422
TRIGGER_TICKS = 292


def append_fields(builder, word, pulses):
    """Append a fixed word of passive fields followed by its scheduled delay."""
    for i, c in enumerate(word):
        width, raw = prime.FIELDS[int(c)]
        builder.append(raw, width, HISTORY*pulses if i+1 == len(word) else "")


def append_trigger(builder):
    """Compile Weight.Six.pack, preserving any supplied following tape."""
    append_fields(builder, "22", 4)
    builder.append(RAW, 114, PRELUDE[::-1])
    append_fields(builder, "022102", 9)
    append_fields(builder, "010000", 5)


def build(i, suffix=""):
    """Produce the unshifted input row, including optional literal continuation."""
    if i < 0:
        raise ValueError("negative input count")
    if set(suffix)-set("01"):
        raise ValueError("expected binary data")
    compiler = _Compiler()
    compiler.append(HEAD[0], 16, "")
    append_fields(compiler, "0000"*i, 2*i)
    append_trigger(compiler)
    if suffix:
        compiler.append(int(suffix[::-1], 2), len(suffix), "")
    return Row(f"{compiler.word:0{compiler.width}b}", 1-compiler.width)


def replay(i, suffix="", backend="auto"):
    """Recover the full count, marker and continuation from one forward orbit."""
    row = build(i, suffix)
    tick = 24*i+TRIGGER_TICKS
    ray = 16+56*i+TRIGGER_WIDTH
    windows = [(tick+t, tick+t-ray+1, 2) for t in range(12*6)]
    if suffix:
        windows.insert(0, (tick, tick-ray-len(suffix)+1, len(suffix)))
    engine, cells = sample(row, windows, backend)
    trits = "".join("2" if x == "1" else y for x, y in cells[-12*6:])
    count = 0
    while trits.startswith(prime.Q):
        count += 1
        trits = trits[len(prime.Q):]
    state = next((b for b, r in enumerate(REGISTER) if trits.startswith(r)), None)
    return engine, count, state, cells[0][::-1] if suffix else ""


def _pass(word, source):
    gain = 0
    while source.startswith(prime.Q):
        source = source[len(prime.Q):]
        gain += 1
    for c in word:
        extra, source = prime.advance(int(c), source)
        gain += extra
    return gain, source


def _active(value, width, source):
    trace = tuple(map(int, source))
    while width > 22:
        step = min(16, width-12)
        trace = prime._piece(step, value % (1 << step), trace)
        width -= step
        value >>= step
    return "".join(map(str, prime._piece(width, value, trace)))


def local():
    """Check both active blocks with arbitrary legal continuations."""
    for i in range(5):
        if prime.route("00001010210", i) != (4, 11):
            raise ValueError("reset")
    for i in range(3):
        for state in (1, 3):
            raw = _active(PAIR_RAW, 108, prime.Q*i + prime.PATTERNS[state])
            delay, marker = _pass("04002102", raw)
            dest = 4-state if i == 0 else state
            if delay != i+18 or not marker.startswith(prime.PATTERNS[dest]):
                raise ValueError(("swap", i, state))
    step, front = _pass("22", REGISTER[0])
    if step != 4 or not front.startswith(prime.PATTERNS[4]):
        raise ValueError("entry")
    for i in range(7):
        incoming = prime.Q*i + (prime.PATTERNS[4] if i < 6 else "2")
        trace = _active(RAW, 114, incoming)
        if not trace.startswith(PRELUDE):
            raise ValueError("preamble")
        delay, marker = _pass("022102", trace[len(PRELUDE):])
        if delay != min(i, 5)+9 or not marker.startswith(prime.PATTERNS[1 if i else 3]):
            raise ValueError(("read", i))
    for i, target in ((1, 0), (3, 1)):
        cost, marker = _pass("010000", prime.PATTERNS[i])
        if cost != 5 or not marker.startswith(REGISTER[target]):
            raise ValueError("exit")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    payload = "01100101110000101100"
    for i in (*range(7), 16, 63):
        engine, count, carry, rest = replay(i, payload, args.backend)
        if (count, carry, rest) != (min(i, 5), int(i == 0), payload):
            raise RuntimeError((i, count, carry, rest))
        print(engine, "input", i, "returned", count, "carry", carry, "payload", rest)


if __name__ == "__main__":
    main()
