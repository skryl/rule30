"""An arbitrary stream of 0110 jobs and the continuously armed 13-tick Canal receiver."""
from argparse import ArgumentParser
from collections import deque
from functools import lru_cache
from typing import NamedTuple

from research.tempo.field_carry_clave import compass_bell_crest_tempo_field_carry_clave as clave
from research.watch_head_canal.chime import watch_head_canal_chime as chime
from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import SLAB
from research.compass.siren.compass_siren import encode
from research.forward_loom.beacon.forward_loom_beacon import cut, site
from research.general.orbits.orbits import cone, first, rewind
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

CYCLE = f"{SLAB:0533b}"[::-1]
LOW = 0x6EC367964B51329C


def slot(j):
    return 2*j+3


def time(j):
    return 104*slot(j)


def date(j):
    return time(j)+1169+1677*(site(slot(j))//533)


@lru_cache(maxsize=64)
def high(j, backend):
    """Only the slot number is used. Blank eastern boundary during reverse evolution."""
    n = slot(j)
    t = time(j)
    terminal = f"{chime.POSITIVE:041b}" + CYCLE[::-1]*(2+8*n)
    result = rewind("0"*t, terminal, len(terminal), backend)
    return result + "0"*(cut(n+1)-site(n)-41)


def install(word, backend="auto"):
    word = binary(word)
    end = cut(slot(2*len(word)+1)+1)
    data = bytearray((CYCLE*(end//533)).encode())
    for j, letter in enumerate(word, len(word)+2):
        if letter == "1":
            n = slot(j)
            data[cut(n):cut(n+1)] = high(j, backend).encode()
    if len(data) != end:
        raise AssertionError("wrong slot extent")
    return Row(data.decode(), 1, CYCLE[::-1], CYCLE)


def source(word, turns):
    """Execute Siren, including all writer phases. Collect actual phase-20 heads."""
    data = deque(encode(clave.writer(word)))
    for j in range(turns):
        for p in range(32):
            b = data.popleft()
            v = clave.COMPILED.program.rules[p] if b == "1" else ""
            data.extend(v)
            if p == 20:
                yield int(b), v
                if v:
                    return


def tap(z, i):
    return (walk(z, 2 << i) ^ z).bit_length()-1


def compare(value, seed, high_bit, command, tape):
    """The full calibrated Binary band includes the header's first cell."""
    bits = command+max((2+high_bit)+3*command, len(tape))+3
    d = 38 if high_bit else 60
    mask = (1 << (d+1)) - (1 << (tap(seed, bits)+1))
    t = 2*(age(command, tape)-age(0, str(high_bit)))
    if (value ^ walk(seed, t)) & mask:
        raise AssertionError(("failed parse", command, tape))


def inspect(row, j, controls=False):
    """Reconstruct the exact launch neighborhood by evolving its own complete cone."""
    s, t = site(slot(j)), time(j)
    left = 1599
    width = left+1800
    raw = cone(row, s+1-left-t, s+1+1800+t)
    image = walk(int(raw[::-1], 2), t) & ((1 << width)-1)
    y = image >> left
    if image & ((1 << left)-1) != int(CYCLE[::-1]*3, 2):
        raise AssertionError("wrong western phase")
    b = y >> 32 & 1
    seed, d = (chime.POSITIVE, 38) if b else (LOW, 60)
    if y >> d & 15 != 6 or y >> tap(seed, 1) & 1 != b:
        raise AssertionError(("raw table or writer", j))
    compare(y, seed, b, 0, str(b))
    if not b:
        compare(walk(y, 6), seed, b, 1, "")
        return 0, ""
    if y != seed:
        raise AssertionError("the active job requires the complete common field")
    z = walk(y, 170)
    compare(z, seed, b, 1, chime.FLAG)
    value = "".join(str(z >> tap(seed, k) & 1) for k in range(2, 6))
    z = walk(z, 12)
    compare(z, seed, b, 2, "110")
    if value != chime.FLAG or any(not z >> tap(seed, k) & 1 for k in (3, 4)):
        raise AssertionError("wrong output word or high pair")
    if controls:
        for v in chime.WORDS:
            q = chime.replay(v)
            if (q.first_loss is not None) != (v == value):
                raise AssertionError(("wrong assignment", v))
        for i in (210, 212):
            if chime.replay(later=i).lock is None:
                raise AssertionError(("missing veto", i))
    return b, value


class Result(NamedTuple):
    cells: int
    misses: int
    launch: int | None
    written: int | None
    front: int | None
    expected: int | None
    checked_through: int
    first_0010: int | None


def replay(word, *, extra=3, through=5000, full=False, controls=False, backend="auto"):
    if extra < 0 or through < 0:
        raise ValueError("negative replay horizon")
    row = install(word, backend)
    misses = 0
    emitted = None
    for j, pair in enumerate(source(word, 2*len(word)+2+extra)):
        actual = inspect(row, j, controls)
        if actual != pair:
            raise AssertionError(("actual Siren appendant", j, actual, pair))
        if pair[0]:
            emitted = j
            break
        misses += 1
    expected = None if emitted is None else date(emitted)
    if full and expected is not None:
        through = expected
    _, observed = first(row, "0010", through, backend, site=-3)
    if observed != (expected if expected is not None and expected <= through else None):
        raise AssertionError(("stationary alarm", through, observed, expected))
    t = None if emitted is None else time(emitted)
    return Result(len(row.data), misses, t, None if t is None else t+170,
                  None if t is None else t+182, expected, through, observed)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--extra", type=int, default=3)
    cli.add_argument("--through", type=int, default=5000)
    cli.add_argument("--full", action="store_true", help="scan through a positive's full date")
    cli.add_argument("--controls", action="store_true")
    cli.add_argument("--backend", default="auto")
    print(replay(**vars(cli.parse_args())))
