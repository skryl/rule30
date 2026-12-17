"""One moving occupancy bit and a single preset trip to site zero."""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import EAST, WEST, WEST_TAIL, bits, strip
from research.general.rule30.rule30 import Row
from research.watch_head_canal.tow_chime.watch_head_canal_tow_chime import BEAT, heard
from research.watch_head_canal.unison.watch_head_canal_unison import PERIOD, SPACE, SOURCE, age, frame, load, tap, walk

PAD = 0x7b2ec0ce


def pin(k):
    return tap(3*k+2)


@lru_cache(maxsize=40)
def offset(n):
    """Two phase choices per address, independent of the input."""
    if n == 0:
        return 0
    k = n-1
    t = offset(k)
    a = 1 << (3*k)
    i = SPACE + pin(k)
    if ((frame(t+a) ^ frame(t+3*a)) >> i) & 1:
        t += 2*a
    if frame(t+a) >> i & 1:
        t += 4*a
    return t


def upper(word, k):
    # Pin and every site farther east repeat after this many strobes.
    z = (offset(k+1)+age(0, load(word))) % (1 << (3*k+3))
    return frame(z) >> (SPACE + pin(k))


def schedule(word, k):
    """External scheduling for a selected address, including virtual visits."""
    tape = load(word)
    states = list(SOURCE.states(tape, k))
    state = states[k][1] if k < len(states) else ""
    return PERIOD*(age(k, state)-age(0, tape)), state


def geometry(t, n):
    if min(t, n) < 0:
        raise ValueError("need nonnegative time and distance")
    k = (43*t+18)//19
    hops = 8+k+(70+59*t-k) % 137 + 137*n
    return 19*hops+46, t+136+65*(hops-1)+39


@lru_cache(maxsize=8)
def adapter(z, t):
    # Earlier samples of the two moving boundary columns suffice.
    a = b = 0
    for r in range(t):
        a |= (z & 1) << r
        b |= ((z >> 1) & 1) << r
        z ^= (z >> 1) | (z >> 2)
    size = 41*t+32
    if not t:
        return bits(PAD, 32)
    terminal = strip(-size-116, size-32) + bits(PAD, 32)
    result = bytearray(size)
    mask = (1 << t) - 1
    shifts = tuple(1 << r for r in range((t-1).bit_length()))
    for i in range(size-1, -1, -1):
        value = a | b
        for shift in shifts:
            value ^= value >> shift
        if terminal[i] == "1":
            value ^= mask
        a, b = value, a
        result[i] = 48 + (a & 1)
    return result.decode("ascii")


def install(z, t, n=0):
    j, _ = geometry(t, n)
    west = strip(0, j-32-42*t)
    return Row(west+adapter(z, t)+bits(z, max(1, z.bit_length())), 0, WEST_TAIL)


def replay(z, t, n=0, flip=False, backend="auto", remote=True):
    """The constructor and station have no tape or empty predicate as arguments."""
    j, end = geometry(t, n)
    x = install(z, t, n)
    cuts = ((t, j),) if flip else ()
    event = walk(z, t) & 1
    high = event ^ int(flip)
    at, loc = (t+5, j-33) if high else (t+136, j-46)
    marker = bits(EAST, 32) if high else bits(WEST, 4)
    engine, rows = sample(x, [(t, j-32, 33), (at, loc-53, 53+len(marker))], backend, flips=cuts)
    if rows != [bits(PAD, 32)+str(event), strip(-53, 53)+marker]:
        raise AssertionError(rows)
    if not remote:
        return engine, high, None
    _, samples = sample(x, ((r, 0, 1) for r in range(end+1)), backend, flips=cuts)
    trace = "".join(samples)
    diff = next((r for r, bit in enumerate(trace) if bit != BEAT[r % 137]), None)
    if diff != heard(trace) or diff != (None if high else end):
        raise AssertionError((high, diff, end))
    return engine, high, diff


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="")
    parser.add_argument("--address", type=int, default=1)
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--local", action="store_true")
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    if set(args.word)-set("01") or args.address < 0:
        parser.error("expected a binary input and nonnegative address")
    t, tape = schedule(args.word, args.address)
    print("selected visit", args.address, "tick", t, "tape", tape or "empty")
    z = upper(args.word, args.address)
    engine, value, arrival = replay(z, t, args.index, args.flip, args.backend, not args.local)
    if bool(value) != (bool(tape) ^ args.flip):
        raise AssertionError("wrong moving occupancy bit")
    print(engine, "contact", value, "alarm", "unchecked" if args.local else arrival)


if __name__ == "__main__":
    main()
