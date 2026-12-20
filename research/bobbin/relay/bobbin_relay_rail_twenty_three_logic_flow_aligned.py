"""A bounded, nondestructive counter test driving a later Rule 30 instruction.

The input counter can be 0 through 4. On a positive count the demonstration
decrements. On zero it loads a fresh literal bit. All rules and data are
fixed at time zero. Only the marker diagnostics decode a trit train.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow import (
    HEAD, PROJECT, TICKS, WIDTH, instruction, tiles,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

Q = "200212201220"
PREAMBLE = "012121202002120121212121221212121212121212122221"
ACTIVE = 0x78B9B77AB25
SPAN = 676
DURATION = 456


def unscan(history, bits):
    """Return the outgoing history and time-zero preimage of a finite word."""
    raw = []
    h = history[::-1]
    for x in bits:
        trits = []
        b = int(x)
        for c in h:
            b ^= c != "0"
            trits.append("2" if b else ("1" if c == "2" else "0"))
        h = "".join(trits)
        raw.append(str(b))
    return h[::-1], "".join(raw)


@lru_cache(None)
def selector():
    prior, active = unscan(Q*5, f"{ACTIVE:046b}"[::-1])
    remaining, post = unscan(prior + PREAMBLE, tiles("0"*20 + PROJECT[4]))
    raw = tiles("100010") + active + post
    if len(raw) != SPAN or remaining != Q*9:
        raise ValueError("incorrect selector or residual phase")
    return raw


def _advance(raw: str, total: int):
    x = int(raw[::-1], 2)
    for _ in range(total):
        x ^= (x << 1) | (x << 2)
    return f"{x % (1 << len(raw)):0{len(raw)}b}"[::-1]


def entrance(i: int):
    if not 0 <= i <= 4:
        raise ValueError("expected a counter in 0..4")
    # Fixed.launch supplies the first 16+56*i rays. Its suffix is arbitrary.
    return _advance(f"{HEAD[0]:016b}"[::-1] + tiles("0"*(4*i)), 24*i)


def port(i: int):
    return 16 + 56*i + SPAN


def seed(i: int, data: int) -> Row:
    if data not in (0, 1):
        raise ValueError("expected one bit")
    raw = (entrance(i) + selector() + instruction("0012", "1100")
           + tiles("0")[:11])
    bits = list(_advance(raw, 2))
    bits[port(i)+985] = str(data)
    return Row("".join(reversed(bits)), 1-len(bits))


def pair_samples(stage: int, ray: int, bound: int = 4):
    for k in range(bound+1):
        t = stage + 12*k + 8
        yield t, t-ray+1, 2


def decode(cells):
    for i, p in enumerate(cells):
        trit = min(2, int(p, 2))
        if trit != 1:
            return i, int(trit == 0)
    raise ValueError("no marker in the advertised range")


def read(row: Row, i: int, *, backend="auto"):
    """The diagnostic bound is constant. The last reported zero is a raw bit."""
    t, n = DURATION-2, port(i)
    probes = [*pair_samples(t, n), *pair_samples(t+TICKS, n+WIDTH)]
    terminal = t + TICKS + 15
    probes.append((terminal, terminal-n-WIDTH-10, 1))
    probes.sort()
    engine, values = sample(row, probes, backend)
    obs = dict(zip(probes, values, strict=True))
    before = decode(obs[p] for p in pair_samples(t, n))
    after = decode(obs[p] for p in pair_samples(t+TICKS, n+WIDTH))
    zero = int(obs[(terminal, terminal-n-WIDTH-10, 1)])
    return engine, before, after, zero


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for i in range(5):
        for data in (0, 1):
            row = seed(i, data)
            engine, first, final, zero = read(row, i, backend=args.backend)
            assert first == (i, int(i == 0))
            assert final == (i-1 if i else data, int(i != 0))
            assert zero == int(final[0] == 0)
            print(f"{engine}  count {i}  pin {data}  selected {first}  "
                  f"updated {final}  raw zero {zero}")


if __name__ == "__main__":
    main()
