"""Replay a Rule 30 countdown that updates four literal register sites.

python3 -m research toffoli_countdown 3 --data 0011
python3 -m research toffoli_countdown 3 --data 0011 --gate exit --verify

The gate flips site 0 iff sites 2 and 3 are both set, preserving site 1.
All site offsets refer to the frame moving one site right per tick.
"""
import argparse

from research.general.packets.relay import evolve, loss, packed, machines
from research.general.counted.wire import B
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.general.weighted.weighted import signs
from research.general.zero.zero_test import wire

TRIT = machines()["trit"]
PERIOD = 3072
CONTROLLER = {
    "body": 0x7E3816262075C5E86DD7E8D9EF6C9D1,
    "exit": 0x7E38162AF6E48FCFCF428E07C746C55,
}


def unpack(n, length):
    return format(n & ((1 << length)-1), f"0{length}b")[::-1]


def valid(data):
    return len(data) == 4 and set(data) <= {"0", "1"}


def encode(count, data="0011", gate="body"):
    """Return physical sites in increasing order. Both exteriors are free."""
    if count < 0 or not valid(data):
        raise ValueError("expected a nonnegative count and four data bits")
    left = data + unpack(CONTROLLER[gate], 123)
    swap = TRIT.packet("swap12")
    return left + B*16 + swap + B*(214 + 256*count) + TRIT.states[1]



def programmed(program, data="0011", gate="body", right="0"):
    """The weighted program must restore trit 1 with nonnegative delay."""
    base = encode(0, data, gate)
    return Row(base[:-16]+wire(program*256)+base[-16:], 0, "0", right)


def count_word(word, data="0011", gate="body", right="0", backend="auto"):
    """After the length-only warmup read until the physical exit signal."""
    code = signs(word)
    row = programmed(code, data, gate, right)
    start = 18*len(code)
    points = [(n*PERIOD, n*PERIOD, 14)
              for n in range(start, start+len(word)+2)]
    _, results = sample(row, points, backend)
    for (t, _, _), raw in zip(points, results):
        yield t, raw[:4], int(raw[13])
        if raw[13] == "1":
            return
    raise ValueError("stop not observed, check the nonnegative sign promise")

def toffoli(data):
    target = int(data[0]) ^ int(data[2:] == "11")
    return str(target) + data[1:]


def replay(count, data="0011", gate="body", right="0"):
    """Only ordinary Rule 30 updates occur between observations."""
    if not right or not set(right) <= {"0", "1"}:
        raise ValueError("the right continuation must be a nonempty binary word")
    ticks = (count+1)*PERIOD
    tail = right * ((2*ticks + len(right)-1)//len(right))
    x = packed(encode(count, data, gate) + tail)
    for k in range(count+2):
        tick = k*PERIOD
        yield tick, unpack(x, 4), (x >> 13) & 1
        if k <= count:
            x = evolve(x, PERIOD)


def guaranteed(row):
    """Retain only the prefix that no right continuation can affect."""
    x, n = packed(row), len(row)
    for _ in range(PERIOD//3):
        assert n >= 6
        n -= loss((x >> (n-6)) & 63)
        x = evolve(x, 3)
    return unpack(x, n)


def verify():
    """Check all data, both controllers, and an exit or decrement.

    The Lean theorem State.positive handles arbitrary positive counts
    by maintaining the changing rail and preserving the two guard tiles.
    """
    for gate in CONTROLLER:
        for i in range(16):
            data = unpack(i, 4)
            live = guaranteed(encode(1, data, gate))
            result = toffoli(data) if gate == "body" else data
            assert live.startswith(encode(0, result, gate))
            assert live[13] == "0"
            stopped = guaranteed(encode(0, data, gate))
            result = toffoli(data) if gate == "exit" else data
            assert stopped[:4] == result and stopped[13] == "1"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int, nargs="?", default=3)
    parser.add_argument("--data", default="0011", help="target, spare, control, control")
    parser.add_argument("--gate", choices=CONTROLLER, default="body")
    parser.add_argument("--word", help="nonnegative signed total over + - . instead of count")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.count < 0 or not valid(args.data):
        parser.error("expected a nonnegative count and four data bits")
    if args.verify:
        verify()
        print("64 exterior-independent transitions checked")
    print("    tick  data  stop")
    if args.word is not None:
        if set(args.word)-set("+-.") or args.word.count("+") < args.word.count("-"):
            parser.error("use a sign word over + - . with a nonnegative total")
        rows = count_word(args.word, args.data, args.gate)
    else:
        rows = replay(args.count, args.data, args.gate)
    for t, state, stop in rows:
        print(f"{t:8d}  {state}  {stop}")
