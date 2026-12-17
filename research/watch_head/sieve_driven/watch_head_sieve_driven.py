"""Two returning pulse pairs before a generated cyclic tag first mark.

The stationary word is always the Sieve guard at sites 7..33.
The round analysis, pin comparisons and optional single-cell edit
are independent checks, not inputs to the ordinary evolution.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Program, evolve, header, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.sieve.watch_head_sieve import ALLOWED, BASE, GUARD, LINE, RAW, number
from research.watch_head.sentry.watch_head_sentry import tick
from research.watch_head.siren.watch_head_siren import LEFT
from research.watch.program.watch_program import STABLE


PROGRAM = Program(("1", "0"))
HEAD = number("1" + header(PROGRAM) + "1")
SPACER = 0x7C980
WRITE = (196, 242)


def install(word):
    if word not in ("", "0", "1"):
        raise ValueError("expected a blank or one-symbol tape")
    upper = evolve(HEAD << 10, 1 + 4 * launch(0, word))
    return Row(f"{BASE:026b}"[::-1] + f"{SPACER:019b}"[::-1] + f"{upper:016b}"[::-1],
               1, LEFT)


@dataclass(frozen=True)
class Record:
    tape: str
    edited: bool
    returned: tuple[int, ...]
    pin_time: int
    pin: int
    payload: int
    low_delay: int
    first: int | None
    stable: int | None


def compare_pin(bits):
    """Both possible continuations use the same 458 surrounding bits."""
    outcomes = []
    for b in (0, 1):
        x = (number(bits) & ~(1 << 32)) | b << 32
        for i in range(427):
            c = 958 >> ((i + 4) % 10) & 1
            if x >> 6 & ((1 << 27) - 1) == number(GUARD):
                outcomes.append(i)
                break
            if i == 426 and x % 8192 in STABLE:
                outcomes.append(None)
                break
            if not c and x & 1:
                raise AssertionError("controller changed before a certificate")
            x = tick(x, c)
    if len(outcomes) != 2 or outcomes[0] not in (12, 32) or outcomes[1] is not None:
        raise AssertionError(("unarmed", outcomes))
    return outcomes[0]


def replay(word, edited=False, backend="auto"):
    if edited and word != "1":
        raise ValueError("no generated one on this branch")
    row = install(word)
    flip = WRITE if edited else None
    mode, rows = sample(row, [(t, 0, 460) for t in range(4501)], backend, flip=flip)
    if word == "1":
        top = number(row.data[45:])
        if evolve(top, 64) != top ^ 1:
            raise AssertionError("tap four")
        if (evolve(top, 196) != evolve(HEAD << 10, 1 + 4 * launch(3, "1"))
                or number(rows[196][242:258]) != evolve(top, 196)):
            raise AssertionError("wrong written suffix")
    first = next((t for t, r in enumerate(rows) if r[7:34] == GUARD), None)
    limit = next((t for t, r in enumerate(rows) if r[:2] == "01"), len(rows))
    stable = next((t for t in range(0, limit, 10) if number(rows[t][1:14]) in STABLE), None)
    z = number(row.data[26:])
    returned = []
    for start in range(0, len(rows) - 20, 20):
        if number(rows[start][1:27]) != BASE or z % 32 not in ALLOWED:
            raise AssertionError(("unready", start))
        for j in range(20):
            t = start + j
            if number(rows[t][27:59]) != z % (1 << 32):
                raise AssertionError(("upper word", t))
            if j == 15:
                gate = z & 1
            if j == 16 and gate:
                payload = z % 128
                if payload % 32 != 17:
                    if rows[t][22:27] != RAW:
                        raise AssertionError(("raw", t))
                    port = start + 4
                    lag = compare_pin(rows[port][1:460])
                    pin = int(rows[port][33])
                    if first != (None if pin else port + lag) or bool(stable) != bool(pin):
                        raise AssertionError(("verdict", pin, first, stable))
                    return mode, Record(word, edited, tuple(returned), port, pin,
                                        payload, lag, first, stable)
                returned.append(t)
            if (rows[t][22:27] == RAW) != (j in (16, 18) and gate):
                raise AssertionError(("false contact", t))
            if flip and t == flip[0]:
                z ^= 1 << (flip[1] - 27)
            c = int(j == 17) if j >= 16 and gate else LINE >> j & 1
            if c != int(rows[t][26]):
                raise AssertionError(("drive", t))
            z = tick(z, c)
    raise AssertionError("missing terminal round")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for tape in ("", "0", "1"):
        print(*replay(tape, backend=args.backend))
    if args.diagnostic:
        print(*replay("1", True, args.backend))
