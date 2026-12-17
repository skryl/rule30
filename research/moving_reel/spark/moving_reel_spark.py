"""A pair of genuine Bobbin highs sets and then uses a persistent marker."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, pair_history
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal, tags
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.moving_reel.bead.moving_reel_bead import nest, pop
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def validate(bits):
    if set(bits)-{"0", "1"}:
        raise ValueError("expected a binary string")


def clock(n):
    return 457+143*n


def encode(bits, *, full=False):
    """Inverse lower probes in physical time columns, with no initial marker."""
    validate(bits)
    times = [0] + [clock(n)+11 for n, b in enumerate(bits) if b == "1"]
    lo = 6-32*clock(len(bits)) if full else -clock(len(bits))-180
    end = times[-1]
    data = bytearray(bit(12+39*end+j) for j in range(lo+end, 6))
    for s, t in reversed(list(zip(times, times[1:]))):
        data.extend(bytes(t-s))
        inner, outer = pair_history(t)
        probe = Inverse(t-s, inner >> s, outer >> s)
        top = 16-t-lo
        for k in range(top+1, len(data)):
            data[k] = bit(12+lo+40*s+k)
        data[top], data[top-1] = probe.b & 1, probe.a & 1
        for k in range(top-2, top-11, -1):
            data[k] = probe.column(42 >> (k-top+10) & 1)
        for k in range(top-11, -1, -1):
            data[k] = probe.column(data[k])
    wall = "".join(str(bit(11+lo-j)) for j in range(143))
    right = "".join(str(bit(18+j)) for j in range(143))
    return Row(data.translate(bytes.maketrans(b"\x00\x01", b"01")).decode(), lo, wall, right)


def halves(bits):
    left = right = ""
    for b in reversed(bits):
        left = nest(left, 2) + "3"*int(b)
        right = "3"*(5-int(b)) + nest(right, 2)
    return left, right


def records(bits):
    validate(bits)
    left, right = halves(bits)
    return tags(left) + "100000"*5 + tags(right) + "0000"


def trace(bits):
    tape = load(records(bits))
    turns = []
    live = True
    for gen, (t, word, state) in enumerate(literal(tape, 2*len(bits)+5)):
        if not word:
            return tuple(turns), t
        if gen < 2 or not live:
            continue
        n, k = divmod(gen-2, 2)
        if n == len(bits):
            if state.write == 0 and state.ones in ((1,)*5, (2,)*5):
                return tuple(turns), None
            raise AssertionError("register missing from alternating tail")
        if k == 0:
            write = pop(t, word, len(halves(bits[n:])[0]))
            if write.write != int(bits[n]):
                raise AssertionError("wrong writing phase")
        else:
            read = pop(t, word, len(nest(halves(bits[n+1:])[0], 1)))
            if write.appended != (read.residue,) or read.write != 0:
                raise AssertionError("wrong reread")
            live = bool(read.appended)
            turns.append((write, read))
    raise AssertionError("missing source certificate")


@dataclass(frozen=True)
class Trial:
    backend: str
    states: str
    inputs: str
    carries: str
    first: int | None
    through: int
    edited: tuple


def replay(bits, backend="auto", *, source=False, full=False, edits=True):
    row = encode(bits, full=full)
    through = clock(len(bits))+143
    name, report = first(row, "0011", through, backend, site=-2)
    clocks = [clock(n) for n in range(len(bits)+1)]
    windows = [(t+d, 5, 5) for t in clocks for d in (0, 11)]
    reads = sample(row, windows, backend)[1]
    states = inputs = carries = ""
    armed = False
    expected = None
    changed = []
    for t, bit_in, before, after in zip(clocks, bits+"0", reads[::2], reads[1::2]):
        a, b = before[4], before[0]
        c, active = after[1], after[4]
        if (a, b, c) != (str(int(armed)), bit_in, str(int(armed and bit_in == "1"))):
            raise AssertionError("wrong input or carry")
        states += a
        inputs += b
        carries += c
        if edits and b == "1":
            # Separate trials changing only the stored bit at contact.
            altered = first(row, "0011", t+20, backend, site=-2, flip=(t, 9))[1]
            if altered != (None if armed else t+20):
                raise AssertionError("unexpected storage edit")
            changed.append(altered)
        if c == "1":
            expected = t+20
            break
        armed |= b == "1"
        if int(active) != armed:
            raise AssertionError("wrong returned register")
    if report != expected:
        raise AssertionError("wrong first report")
    if source:
        actual, blank = trace(bits)
        if (report is None) != (blank is None) or len(actual) != min(len(bits), len(states)):
            raise AssertionError("source outcome mismatch")
        for n, (write, read) in enumerate(actual):
            d = 2-int(states[n])
            q = int(inputs[n])
            if (write.residue, write.write, read.residue) != (d, q, 3-d+q):
                raise AssertionError("read disagrees with FIFO")
            if not read.appended and carries[n] != "1":
                raise AssertionError("erasure disagrees with carry")
    return Trial(name, states, inputs, carries, report, through, tuple(changed))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--source", action="store_true", help="expand the exponential raw input")
    parser.add_argument("--full", action="store_true", help="install the full exterior patch")
    parser.add_argument("--no-edits", action="store_true")
    args = parser.parse_args()
    print(replay(args.bits, args.backend, source=args.source, full=args.full, edits=not args.no_edits))
