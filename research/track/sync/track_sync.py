"""One phase-four alarm appointment per dyadic Track width.

The source and calendar checks use integer arithmetic. An independent
four-input small-clock example runs literal Rule 30 through the receiver.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.track.singleton.track_singleton import body
from research.watch_head_canal.solo.watch_head_canal_solo import walk
from research.watch_head_canal.welcome.watch_head_canal_welcome import EXE, replay

PAYLOAD = "00100"
SOURCE = track(PAYLOAD).program
TARGETS = ("10000000", "001000000000"+encode(PAYLOAD))
VAL0, VAL1 = (body(v)+2 for v in TARGETS)


def height(word):
    n = len(word)
    m, r = divmod(n, 5)
    if not m or r or m & (m-1):
        raise ValueError("width must be 5 times a power of two")
    encode(word)
    return m.bit_length()-1


def duration(word):
    """An affine expression on the initial X digits, no command replay."""
    h = height(word)
    k = 40*len(word)-20
    return ((VAL0+(VAL1-VAL0)*int(word[2 << h])) << (3*k)) - (body(encode(word))+1)


@lru_cache(maxsize=2)
def calendar(h):
    """Exactly the Lean product for the two smallest example widths."""
    if h not in (0, 1):
        raise ValueError("example product is exponential in width, use h=0 or h=1")
    result = 1
    for letters in product("01", repeat=5 << h):
        d = duration("".join(letters))
        result *= 2*(d//2)+1
    return result


def check(word):
    """Replay every raw instruction through the candidate, and the positive tail."""
    h = height(word)
    if word[0] != "0" or word[4 << h] != "0":
        raise ValueError("the two outer sampled letters must be zero")
    k = 40*len(word)-20
    b = int(word[2 << h])
    tape = encode(word)
    witness = {}
    for j, (phase, v) in enumerate(SOURCE.states(tape, k+20)):
        if j in (k-10, k, k+1, k+10, k+20):
            witness[j] = phase, v
    phase, v = witness[k]
    if (phase, v) != (4, TARGETS[b]):
        raise AssertionError(("wrong generated state", word, phase, v))
    if not b and (witness[k-10][1], witness[k+10][1], witness[k+20][1]) != (
            "1000000000", "1000000000", ""):
        raise AssertionError("wrong terminal chain")
    if b and not witness[k+20][1]:
        raise AssertionError("immortal branch stopped")
    initial = body(tape)+1
    now = ((body(v)+1) << (3*k))-initial
    later = ((body(witness[k+1][1])+1) << (3*k+3))-initial
    d = duration(word)
    if not (now < d < later and now+(1 << (3*k)) == d and d % 2 == 1):
        raise AssertionError("not strictly inside the command")
    if ((initial+d) >> (3*k+1)) % 2 != b:
        raise AssertionError("wrong phase-four voltage")
    return k, b, d


def synchronized(word):
    """Check the common physical date, including the table and input rail."""
    h = height(word)
    k, b, d = check(word)
    common = calendar(h)
    factor, rem = divmod(common, d)
    period = 1 << (sum(map(len, SOURCE.rules))+len(word))
    if rem or factor % 2 != 1 or factor*period*d != period*common:
        raise AssertionError("wrong odd stride")
    return k, b, factor, period*common


def fixture(backend="auto"):
    """First bit chooses the odd stride, second bit controls the receipt."""
    seed = 3 << 127
    tap = (walk(seed, 16) ^ seed).bit_length()-1
    for a, b in product("01", repeat=2):
        initial = body(a+b)+1
        d = 8*(body(b)+2)-initial
        scale = 99//d
        z = walk(seed >> tap, scale*initial)
        receipt = replay(z, 99, backend=backend)
        if (walk(z, 99) & 1) != 1-int(b) or (receipt[1] is not None) != (b == "1"):
            raise AssertionError("wrong rank-four appointment")
        yield a+b, d, scale, receipt


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = arg.parse_args()
    print("Raw Track and integer calendar, no large Rule 30 evolution")
    for h in range(2):
        for bit in "01":
            word = "0"*(2 << h)+bit+"0"*((3 << h)-1)
            k, b, f, t = synchronized(word)
            print(word, "k", k, "pin", b, "stride bits", f.bit_length(), "date bits", t.bit_length())
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    print("Separate small Rule 30 fixture, common physical tick 99")
    for row in fixture(args.backend):
        print(*row)


if __name__ == "__main__":
    main()
