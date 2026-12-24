"""A compiled gate chain launches recurrent two-record writes at a bank tap."""

from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.logic_return import (
    bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_cross as cross,
)
from research.coupler.stripe_select.coupler_stripe_select import word
from research.coupler.stripe_select.coupler_stripe_select_code import inverse
from research.coupler.stripe_select.coupler_stripe_select_gate import (
    Combine, Put, advance, build, gate, receiver,
)
from research.coupler.stripe_select.coupler_stripe_select_return import Recall
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


bank = cross.bank
TAPS = (30, 118, 214124)
# First phase whose one-tick table is odd, in order of number of lower bits.
PHASES = (3, 0, 3)
PROGRAM = (Combine(Put(0, 0), 6), Recall(1), Put(1, 0))


def ticks(op):
    if isinstance(op, Recall):
        return op.first+op.second+4
    if isinstance(op, Combine):
        return op.put.delay+op.delay+4
    return op.delay


def execute(op, b):
    if isinstance(op, Recall):
        return 1 ^ op.p ^ b
    if isinstance(op, Combine):
        return gate(op.table, execute(op.put, b), op.put.p ^ b)
    return (op.p if b else op.q) ^ op.fresh


def compile_tape(ops):
    z, i = 0, 1
    for op in reversed(ops):
        if isinstance(op, Recall):
            i -= 1
            if z >> i:
                raise AssertionError("missing spare cell")
            z = inverse(z | (advance(526, 4) << i), i+10, 4) % (1 << i)
            z, i = build(z, i, Put(0, 0, 0, op.second))
            op = Put(op.p, op.p, 1-op.p, op.first)
        elif isinstance(op, Combine):
            z, i = receiver(z, i, op.table, op.delay)
            op = op.put
        z, i = build(z, i, op)
    return z, i


@lru_cache(maxsize=16)
def sender(program, n):
    duration = sum(map(ticks, program))
    ops = program + (Put(1, 0, 0, 64*(7-duration % 7)),)
    z, i = compile_tape(ops)
    lag = 7*(4-PHASES[n]) % 28
    end = lag+sum(map(ticks, ops))
    if end % 7 or end % 4 != PHASES[n]:
        raise AssertionError("wrong timing")
    length = i+2*lag
    data = inverse(z, i, lag)
    x = data | (2 << length)
    before = []
    for _ in range(end):
        before.append(((x >> 1) & 1, (x >> 2) & 1))
        x ^= (x >> 1) | (x >> 2)
    return ops, word(data, length), tuple(before), lag


@lru_cache(maxsize=16)
def field(program, low):
    n = len(low)
    if n > 2 or any(b not in (0, 1) for b in low):
        raise ValueError("the short replay uses zero to two lower bits")
    ops, tape, pairs, lag = sender(program, n)
    t = len(pairs)
    if n < 2:
        west, j, _, delta = bank.prepare(pairs, low, 128)
    else:
        # Use the settled 16-tick columns to avoid simulating the full
        # two-hundred-thousand-cell prefix through its setup interval.
        cols = cross.board()
        j = len(cols)
        delta = 2*t-(j-1)
        length = 28*t-delta
        p = t
        for k, b in enumerate(low):
            if (cols[TAPS[k]] >> ((p-cross.BASE) % 16)) & 1 != b:
                p += 4 << k
        bg = bank.periodic(p % 4)
        top = "".join(str((z >> ((p-cross.BASE) % 16)) & 1) for z in reversed(cols[1:]))
        base = "".join(str(bg >> (i % 28) & 1) for i in range(0, j-length-57, -1))
        packed = bank.bridge.inverse(pairs, top+base)
        if packed[length:] != bank.WEST*2:
            raise AssertionError("wrong western phase")
        west = packed[:length][::-1]
    if j != TAPS[n]:
        raise AssertionError("wrong tap")
    return ops, t, j, lag, delta, west+tape[1:]


def seed(program, low, b):
    if b not in (0, 1):
        raise ValueError("binary starting address required")
    _, t, _, _, _, data = field(tuple(program), tuple(low))
    return Row(data+str(int(b))+"1", 1-28*t, left=bank.WEST)


def decode(events):
    """Recover commands after the first event from one prior bit."""
    prior = None
    for now, later in zip(events, events[1:]):
        if now is not None:
            prior = now
        elif prior is not None and later is None:
            prior ^= 1
        yield prior


def replay(program, low, b, backend="auto", visits=128):
    x = seed(program, low, b)
    ops, t, j, lag, delta, _ = field(tuple(program), tuple(low))
    half = 4 << len(low)
    if visits < 2*half:
        raise ValueError("request at least one cycle")
    # Check every command at the actual transfer, including the identity footer.
    windows, values = [], []
    u = lag
    i = x.start+len(x.data)-2+delta-2*lag
    for op in ops:
        windows.append((u, i-delta+u, 2))
        values.append(f"{b}1")
        b = execute(op, b)
        u += ticks(op)
        i -= 2*ticks(op)
        if isinstance(op, Combine):
            i += 8
        if isinstance(op, Recall):
            i += 9
    if u != t or i != 1:
        raise AssertionError("missed the final port")
    for k, v in enumerate(low):
        windows.append((t, TAPS[k]-t, 1))
        values.append(str(v))
    start = t + 8*(2*half+20)
    for s in range(t, start+visits+4):
        windows.append((s, j-s-2, 8))
    engine, data = sample(x, windows, backend)
    if values != data[:len(values)]:
        raise AssertionError("gate chain or lower registers")
    frames = [tuple(map(int, v)) for v in data[len(values):]]
    if frames[0][2] != b or frames[2][5:7] != (0, 1):
        raise AssertionError("wrong first address or initialization")
    choice = b ^ frames[0][0]
    if frames[3][5:] != (choice, choice, 1) or frames[4][7] != 1-choice:
        raise AssertionError("wrong first selected write")
    events = tuple(f[6] if c[5:7] == (0, 1) else None
                   for c, f in zip(frames[1:], frames[2:]))
    for k, a in enumerate(decode(events)):
        if a is not None and a != frames[k][2]:
            raise AssertionError(("event decoder", t+k))
    flags, seen = [], set()
    for k, row in enumerate(frames[:-3]):
        p, guard, a, high = row[:4]
        c, d = frames[k+1][5:7]
        e, f = frames[k+2][5:7]
        if guard or not high or frames[k+1][2:5] != (p ^ a, 1, 1-a):
            raise AssertionError(("control", t+k))
        if (e, f) != (a & (1-c), (1-a) ^ (c | d)):
            raise AssertionError(("memory", t+k))
        if frames[k+3][7] != e ^ (f | frames[k+2][7]):
            raise AssertionError(("next use", t+k))
        if k >= half and frames[k-half][2] == a:
            raise AssertionError(("missing alternation", t+k))
        if k >= 1:
            if ((e, f) == (0, 1)) != ((c, d) != (0, 1) and not frames[k-1][0]):
                raise AssertionError(("marker return", t+k))
            if (c, d) == (0, 1):
                flags.append(k-1)
                if frames[k+2][5:] != (a, a, 1):
                    raise AssertionError(("no new command", t+k))
        if not c and start <= t+k < start+2*half:
            seen.add((a, d))
    if not {(0, 0), (0, 1), (1, 1)} <= seen:
        raise AssertionError("missing settled write")
    return engine, t, b, choice, tuple(flags), events


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--low", default="0", help="zero to two lower bits")
    parser.add_argument("--address", type=int, choices=(0, 1), default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, t, b, choice, flags, _ = replay(
        PROGRAM, tuple(map(int, args.low)), args.address, args.backend)
    print(f"{engine}  tick {t}  final command {b}  first write {choice}")
    print("01 pairs at", *(t+2+u for u in flags[:10]))


if __name__ == "__main__":
    main()
