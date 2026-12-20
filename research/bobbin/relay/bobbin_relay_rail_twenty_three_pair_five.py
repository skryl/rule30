"""Five physical states with a common cut, including one extra Q pulse.

The "tables" and "lever" encodings use different fifth labels.
"fast" uses the lever labels, with each command followed by two fixed
controls and an explicit passive spacer. The last command needs no spacer.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat_return import (
    initial, pack,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple import HISTORY
from research.general.orbits.orbits import sample


TABLES = {"S": "02134", "C": "10423", "M": "10322"}
LEVER = {"0": "41032", "1": "20143"}
TRIPLES = {"0": "10342", "1": "23014"}
MODES = {"tables": TABLES, "lever": LEVER, "fast": TRIPLES}
MARKS = ("12202122", "200212200020", "20020201222", "202121212", HISTORY[::-1])
HOT = tuple("".join("1" if c == "2" else "0" for c in s) for s in MARKS)
U1 = "00011000000"
U2 = "010011000000"
PRIOR = ("2122121212120020201220021221212121212120202020202021221212201220"
         "212012201220")


def compose(a, b):
    return "".join(b[int(c)] for c in a)


def closure(gates):
    """Shortest words, including the empty identity word."""
    q = ["01234"]
    words = {"01234": ""}
    for f in q:
        for key, g in gates.items():
            h = compose(f, g)
            if h not in words:
                q.append(h)
                words[h] = words[f]+key
    return words


def table(builder, key):
    if key == "S":
        builder.append(0x14C, 10, "12121")
        pack(builder, field("00000"), 4)
    elif key == "C":
        pack(builder, field(U1), 9)
        builder.append(0x1154D4675CCA82B, 58, "120200121202021200202020122212122000"[::-1])
        pack(builder, field("000000"+U1+U2), 24)
    else:
        builder.append(0x16357ECC, 32, "01220122012202121202001"[::-1])
        pack(builder, field("010000"), 5)


def lever(builder, bit):
    builder.append(0x32DB8791B33CD1C1A65DA1A3FEEC70+int(bit), 118, PRIOR[::-1])
    pack(builder, field("00000"+U1), 13)


def wash(builder):
    """Clear a D-tick history. Skip identical tiles after synchronization."""
    ticks = builder.depth
    if ticks % 12:
        raise ValueError("spacer requires an integral pulse count")
    target = masks(HISTORY*(ticks//12))
    left = ticks
    while builder.planes != target and left:
        builder.append(0x3E28, 14, "")
        left -= 1
    if builder.planes != target:
        raise ArithmeticError("passive spacer failed to clear the carry history")
    builder.word |= (0x3E28*((1 << (14*left))-1)//0x3FFF) << builder.width
    builder.width += 14*left
    builder.depth = 10*ticks
    builder.planes = masks(HISTORY*(builder.depth//12))


@dataclass(frozen=True)
class Cut:
    tick: int
    ray: int

    @property
    def site(self):
        return self.tick-self.ray+1

    def observations(self):
        return [(self.tick+i, self.site+i, 1) for i in range(12)]


def assemble(mode, word):
    """Return a finite blank-exterior row and data-independent sampling cuts."""
    if mode not in MODES or set(word)-set(MODES[mode]):
        raise ValueError("unknown mode or instruction")
    b = _Compiler()
    b.append(HEAD[0], 16, "")
    cuts = [Cut(0, 16)]
    for i, c in enumerate(word):
        if mode == "tables":
            table(b, c)
        elif mode == "lever":
            lever(b, c)
        else:
            for bit in c+"01":
                lever(b, bit)
            if i+1 < len(word):
                wash(b)
        cuts.append(Cut(b.depth, b.width))
    return initial(b), tuple(cuts)


def decode(s):
    matches = [i for i, code in enumerate(HOT) if s.startswith(code)]
    if len(matches) != 1:
        raise ValueError(f"unknown register trace {s!r}")
    return matches[0]


def observe(row, cuts, backend="auto"):
    """Read all five states from the raw orbit, without consulting the program."""
    windows = [probe for cut in cuts for probe in cut.observations()]
    engine, bits = sample(row, windows, backend)
    return engine, [decode("".join(bits[i:i+12])) for i in range(0, len(bits), 12)]


def reference(mode, word):
    states = [2]
    for key in word:
        states.append(int(MODES[mode][key][states[-1]]))
    return states


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=MODES)
    parser.add_argument("word", help="SCM for tables, binary for lever and fast")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    row, cuts = assemble(args.mode, args.word)
    engine, states = observe(row, cuts, args.backend)
    print("engine", engine, "seed width", len(row.data))
    print("instruction tick site label raw_high")
    for key, cut, state in zip("-"+args.word, cuts, states, strict=True):
        print(key, cut.tick, cut.site, state, int(state != 0))
    if states != reference(args.mode, args.word):
        raise RuntimeError("wrong state on orbit")


if __name__ == "__main__":
    main()
