"""First generated 0110 with intervening generated-record copies.

Run with --native /path/to/guard-bank to recompute the n=0 anchor
tap over all 2**30 ordinary ticks. The detector replay starts at
contact. The full installation and infinite silence are Lean results.
"""
import argparse
import subprocess

from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import PACKET


CELL = "0000001"
MARK = "0110"
PROGRAM = Program((CELL, "000111", "1", "", "", "0", "110"))
RAW = "".join(PROGRAM.rules)
ANCHOR = Row(f"{0x24:011b}"[::-1]+RAW, 1, wall(0), "0")
STAMP = wall(11)[:511][::-1] + f"{PACKET:016b}"[::-1]
# Finite native replay result, used only in the n=0 contact-cone check.
TAP = -47


def source(n, b):
    """Replay ordinary cyclic tag steps and independently sum their costs."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative index and bit")
    stem = "00100010000000" + "1000000"*n + "0000"
    j = len(stem)
    m = 4+7*n
    k = j+m
    word = stem + ("1" + "0"*(m-1))*b
    states = list(PROGRAM.states(word, k+m+14))
    if states[j] != (4, word[j:] + "1110" + CELL*n):
        raise AssertionError("first generated pass")
    if states[k] != (1, str(int(b)) + "110" + CELL*n):
        raise AssertionError("head mismatch")
    contained = [i for i, (_, tape) in enumerate(states) if MARK in tape]
    heads = [i for i, (_, tape) in enumerate(states) if tape.startswith(MARK)]
    if b:
        if contained or states[k+m] != (5, "0001111") or states[k+m] != states[k+m+7]:
            raise AssertionError("failed quiet cycle")
    else:
        if contained[0] != j+3 or heads != [k]:
            raise AssertionError("wrong mark times")
        if states[-1][1] or len(states) != k+m+3:
            raise AssertionError("wrong empty time")
        for z in range(n):
            i = j+4+7*z+6
            tail = CELL*(n-z-1) + MARK + CELL*z
            if states[i:i+2] != [(0, "1"+tail), (1, tail+CELL)]:
                raise AssertionError("missing record copy")
    elapsed = 0
    for i, (phase, tape) in enumerate(states[:k]):
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        cost = sum((1+int(d)) << h for h, d in enumerate(emit))
        elapsed += ((1 if high else 3) << i) + (cost << (i+1+len(tape)))
    if elapsed % 2 != 1 or elapsed != age(k, states[k][1])-age(0, word):
        raise AssertionError("bad strobe sum")
    modulus = 1 << (k+701)
    odd = (-pow(elapsed, -1, modulus)) % modulus
    ticks = 128*(1+odd*elapsed)
    if ticks % (128*modulus):
        raise AssertionError("misaligned moving return")
    return word, k, elapsed, ticks


def placement(tap=TAP):
    """Alignment of the quiet anchor relative to the first sender."""
    distance = 12-tap
    offset = 30 + (-(49+distance)) % 128
    if offset % 41 == 0:
        offset += 128
    lag = 19+offset+distance
    if lag % 128 or tap-offset+lag != 31 or offset % 41 == 0:
        raise AssertionError("alignment")
    return offset, lag


def plate(b, backend="auto"):
    if b not in (0, 1):
        raise ValueError("expected a contact bit")
    offset, lag = placement()
    roof = 29-offset+lag
    _, (tail,) = sample(ANCHOR, [(lag, 32+offset, roof-31)], backend)
    row = Row(f"{STOCK | b << 30:031b}"[::-1] + tail, 1, wall(PHASE), "0")
    if row[31] != b or not tail.endswith(RAW):
        raise AssertionError("missing contact or program")
    return row


def replay(b, backend="auto", *, flip=False):
    """Optionally change site 31, in a separate contact-state copy."""
    row = plate(b, backend)
    mode, rows = sample(row, [(t, -510, 542) for t in range(388)], backend,
                        flip=(0, 31) if flip else None)
    if int(rows[0][-1]) != b:
        raise AssertionError("bad literal pin")
    first = next((i for i, bits in enumerate(rows) if bits.startswith(STAMP)), None)
    if first != (None if b ^ flip else 72):
        raise AssertionError("bad stationary report")
    if b ^ flip:
        if int(rows[42][511:522][::-1], 2) not in LOCKS[(PHASE+42) % 13]:
            raise AssertionError("missing lock")
        if any(bits[510:512] == "01" for bits in rows):
            raise AssertionError("quiet station hit")
    return mode, first


def native(exe):
    """Advance four closed 128-bit right-moving strips through rank 23."""
    specs = [(ANCHOR, 28), (plate(0), 106), (plate(1), 106), (ANCHOR, 29)]
    starts = [sum(row[top-127+i] << i for i in range(128)) for row, top in specs]
    words = [z for x in starts for z in (x % (1 << 64), x >> 64)]
    ticks = 128 << (source(0, 0)[1]+1)
    line = " ".join(map(str, [ticks, 1]+words)) + "\n"
    runs = subprocess.check_output([exe], input=line, text=True).splitlines()
    if list(map(int, runs[0].split())) != words:
        raise AssertionError("different initial strips")
    after = list(map(int, runs[1].split()))
    diffs = [x ^ (after[2*i] + (after[2*i+1] << 64)) for i, x in enumerate(starts)]
    taps = [top-128+v.bit_length() for (_, top), v in zip(specs, diffs)]
    if taps != [TAP, 31, 31, TAP]:
        raise AssertionError("unexpected rightmost change")
    return ticks, taps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    args = parser.parse_args()
    if args.native:
        print("native rank check", native(args.native))
    for bit in (0, 1):
        word, k, count, ticks = source(0, bit)
        print(word, "command", k, "strobes", count, "contact bits", ticks.bit_length())
        print("ordinary", replay(bit), "flipped", replay(bit, flip=True))
