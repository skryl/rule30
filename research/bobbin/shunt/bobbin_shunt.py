"""Switch a later X / 0 / Z command using two phase-three decisions.

Replay from the real Weft precursor. A replacement changes just one
generated source sweep. The queue and the Duet outlet are tested
separately. This does not simulate the large physical clock.
"""

from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.bobbin.weft.bobbin_weft import accepted, resume
from research.copper_guard.atlas.copper_guard_atlas import controller
from research.forward_loom_bobbin.overview.forward_loom_bobbin import P, TABLE, X, Y, Z
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES, W
from research.general.rule30.rule30 import binary

PULSE = (Y, X, P, X)
WIDTH = 32970
LOW = (808, 754, 686, 708)
HIGH = (18533, 18534, 18501, 18463)
LOW_WRITER = ((867, 865, 867, 865), (768, 765, 768, 765),
              (747, 739, 747, 739), (777, 784, 777, 784))
HIGH_WRITER = ((18572, 18577, 18577, 18550), (18567, 18576, 18562, 18563),
               (18504, 18588, 18515, 18539), (18567, 18501, 18590, 18531))


def parts(bits):
    v = binary(bits)
    if len(v) % 2:
        raise ValueError("expected pairs of bits")
    return tuple(int(v[j:j+2], 2) for j in range(0, len(v), 2))


def frame(i, c, gaps):
    a, b = divmod(c, 2)
    drum = [W[(i-k) % 4] for k in range(4)]

    def copies(k, bit, n):
        slot = PULSE[(i-k) % 4] if bit else "00000" if gaps else ""
        return slot*n

    word = (copies(0, b, 2)+drum[0]+copies(1, a, 2030)+copies(1, b, 45)
            +"".join(drum[1:])+copies(0, b, 433)+"".join(drum)
            +copies(0, 1-a, 2030)+copies(0, 1-b, 480))
    if len(word) != WIDTH+12550*gaps:
        raise AssertionError("wrong register width")
    return word


def page(i, bank, gaps=False):
    return ("".join(frame(i, c, gaps) for c in bank)
            +"".join(W[(i-j) % 4] for j in range(3)))


def seed(bits):
    return page(0, parts(bits), True)


class Packet(NamedTuple):
    writer: int
    word: str
    received: int
    issued: str


class Reading(NamedTuple):
    start: int
    stage: int
    operands: tuple[int, ...]
    selected: int
    low: Packet
    high: Packet
    next_values: tuple[int, ...]
    next_width_change: int


def execute(t, tape, writers):
    """Use actual pop/append commands to find the first delivered high."""
    end = t+len(tape)
    q = deque(tape)
    result = {}
    for r in range(len(tape)):
        bit = q.popleft()
        if bit == "1":
            packet = TABLE[(t+r) % 5]
            if r in writers:
                # len(q) counts all bits still queued in front of this packet.
                first = t+r+1+len(q)+packet.index("1")
                result[r] = Packet(t+r, packet, first, TABLE[first % 5])
            q.extend(packet)
    if set(result) != writers:
        raise AssertionError("producer missing")
    new = "".join(q)
    for p in result.values():
        if new[p.received-end] != "1":
            raise AssertionError("arrival was lost")
    return new, result


def registers(tape, i, count):
    return tuple(int(tape[WIDTH*j+HIGH[i]]+tape[WIDTH*j+LOW[i]], 2)
                 for j in range(count))


def observe(bank, n, t, tape, index=0, replacement=None):
    """Track the same two producers for all substitutions at one register."""
    if not 0 <= index < len(bank) or n < 0:
        raise ValueError("invalid register or sweep")
    i = (n+1) % 4
    k = (i+1) % 4
    if t % 5 != PHASES[i] or tape != page(i, bank):
        raise ValueError("expected the unmodified start of a generated sweep")
    operands = registers(tape, i, len(bank))
    if operands != tuple((c+n) % 4 for c in bank):
        raise AssertionError("wrong changing operands")
    start = WIDTH*index
    c = bank[index]
    lo, hi = start+LOW[i], start+HIGH[i]
    lw, hw = start+LOW_WRITER[i][c], start+HIGH_WRITER[i][c]
    if (t+lo) % 5 != 3 or (t+hi) % 5 != 3 or not lo < lw < hi < hw:
        raise AssertionError("wrong command order or phase")
    old = operands[index]
    new = old if replacement is None else replacement
    if new not in range(4):
        raise ValueError("replacement must be a two-bit value")
    a, b = divmod(new, 2)
    z = tape[:lo]+str(b)+tape[lo+1:hi]+str(a)+tape[hi+1:]
    following, packets = execute(t, z, {lw, hw})
    low, high = packets[lw], packets[hw]
    u = t+len(z)
    if low.received != u+start+LOW[k]+b or high.received != u+start+HIGH[k]+a+b-1:
        raise AssertionError("wrong packet displacement")
    if low.issued != ("0", Z)[b] or high.issued != (X, "0", Z)[a+b]:
        raise AssertionError("wrong phase selection")
    expected = page(k, bank)
    shift = len(following)-len(expected)
    if shift != new.bit_count()-old.bit_count():
        raise AssertionError("wrong global displacement")
    after = registers(following, k, len(bank))
    if after[index] != (new+1) % 4:
        raise AssertionError("wrong local result")
    if new == old and following != expected:
        raise AssertionError("lost the four-sweep cycle")
    if new == (old ^ 1):
        for j in range(index+1, len(bank)):
            if (operands[j] ^ old) % 2 == 0 and after[j] != ((operands[j]+1) % 4 ^ 3):
                raise AssertionError("lost downstream fan-out")
    return Reading(t, i, operands, new, low, high, after, shift), following


def run(bits, n=0, steps=4, index=0, replacement=None):
    """Run n sweeps, then inspect steps more. Edit only the last one."""
    bank = parts(bits)
    if n < 0 or steps <= 0 or not 0 <= index < len(bank):
        raise ValueError("invalid register, sweep or count")
    t, v = resume(seed(bits))
    for j in range(n+steps):
        d = replacement if j+1 == n+steps else None
        u = t+len(v)
        record, v = observe(bank, j, t, v, index, d)
        if j >= n:
            yield record
        t = u


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="one high/low pair per register")
    parser.add_argument("--table", default="0110")
    parser.add_argument("--control", default="00")
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--sweep", type=int, default=0)
    parser.add_argument("--steps", type=int, default=4)
    parser.add_argument("--replace", choices=("00", "01", "10", "11"))
    args = parser.parse_args()
    mode, flag, out = controller(args.table, args.control)
    print("Controller", mode, "decision", flag, "outlet", out)
    if flag:
        print("First empty from precursor", accepted(seed(args.bits)))
    else:
        value = int(args.replace, 2) if args.replace else None
        for row in run(args.bits, args.sweep, args.steps, args.index, value):
            print(row)
