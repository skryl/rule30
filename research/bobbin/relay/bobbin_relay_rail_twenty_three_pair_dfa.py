"""Four-state Rule 30 instructions with one raw zero flag per boundary.

A table of four integers specifies each state transition. No trace of the
running state is required to compile the strip or read its probe.
"""
from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import WORDS, emit
from research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple import HISTORY
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


LEAD = "012221212200002020122121221212002122120021"
INDEX = (3, 1, 0, 2)
OUTGOING = (3, 0, 2, 1)


def pulse(builder, word, count):
    bits = field(word)
    builder.append(int(bits[::-1], 2), len(bits), HISTORY*count)


def emit_map(builder, mapping):
    if len(mapping) != 4 or any(i not in range(4) for i in mapping):
        raise ValueError("expected four state numbers in 0..3")
    pulse(builder, "0000", 3)
    builder.append(0x1319E90E0B8, 44, LEAD[::-1])
    pulse(builder, "000000" + "0" + "010011000000", 16)
    table = "".join(str(OUTGOING[mapping[i]]) for i in INDEX)
    emit(builder, "R")
    for gate in WORDS[table]:
        emit(builder, gate)
    pulse(builder, "001000000001001110100000", 19)


def prepare(maps):
    """Compile one initial row with state zero and blank exteriors."""
    builder = _Compiler()
    builder.append(HEAD[0], 16, "")
    for mapping in maps:
        emit_map(builder, mapping)
    pulse(builder, "0", 0)
    return Row(f"{builder.word:0{builder.width}b}", 1-builder.width)


def window(j):
    if j < 0:
        raise ValueError("negative command index")
    return 15+1002*j, -11-501*j, 1


def probes(row, count, *, backend="auto"):
    """Read only the zero flag, including the initial and final boundaries."""
    if count < 0:
        raise ValueError("negative command count")
    engine, raw = sample(row, [window(j) for j in range(count+1)], backend)
    return engine, "".join(raw)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("maps", nargs="*", default=["1111", "0201", "0123", "0201"])
    args = parser.parse_args()
    row = prepare(tuple(map(int, word)) for word in args.maps)
    engine, flags = probes(row, len(args.maps))
    print(f"{engine}   patch {len(row.data)}   blank exteriors")
    print(" j   tick    site  zero   next")
    for j, flag in enumerate(flags):
        t, x, _ = window(j)
        word = "" if j == len(args.maps) else args.maps[j]
        print(f"{j:2} {t:6} {x:7}   {flag:>3}   {word}")


if __name__ == "__main__":
    main()
