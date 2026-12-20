"""Run a two-slot Rule 30 FIFO with a cyclic tag program or a delayed 1 / 01 loop."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_burst as burst
from research.track.spool import spindle_watch as watch
from research.track.spool import spindle_watch_four as four

TAPES = ("", "0", "1", "00", "01", "10", "11")
WORDS = (0x1800, 0x5800, 0x5300, 0x4C00, 0x6C00, 0x0600, 0x6B00)
ALPHABET = "ACDEMI"
GATES = ((26, 15, 0x82F065), (30, 18, 0x385BF9EA), (34, 21, 0x24BD5C77D),
         (34, 21, 0x7FE0DC8A), (30, 18, 0x24B0C39A), (24, 14, 0xE30C5E))
ACTIONS = ("1064352", "0124356", "0163452", "4136205", "1123456", "0123456")
COMPACT = ((21, 13, 0x13A761), GATES[3])
ADAPTERS = (0x4487FC, 0x55394C, 0x862F28, 0x2AE3D0C, 0x185AC94, 0x201E3CB, 0x4A3358,
            0x20E3445, 0x20E1EA7, 0x1ABBAB, 0x201CA31, 0xA248CC, 0x2AE172C, 0x860CCC,
            0x551151, 0x51EC3F)

# Short scripts before padding. Each row indexes a source, each column a target.
# SWAPS exchanges two states. MERGES changes only the source into the target.
SWAPS = (
    "- ACD CEECECE ACECEEAEA AECEEAEAC ADEAECEEA CDEECEE",
    "ACD - CDEEAEE ECEEAEC CECEEAE DEAECEE CEEAECE",
    "CEECECE CDEEAEE - ACEEAEACEACEE AEEAEACEACEEC AECEAEEEAEAEE D",
    "ACECEEAEA ECEEAEC ACEEAEACEACEE - C CDECEEE EEACEAEEEAECE",
    "AECEEAEAC CECEEAE AEEAEACEACEEC C - DECEEEC ADEEAEAEAEEEE",
    "ADEAECEEA DEAECEE AECEAEEEAEAEE CDECEEE DECEEEC - EACEAEEEAECEE",
    "CDEECEE CEEAECE D EEACEAEEEAECE ADEEAEAEAEEEE EACEAEEEAECEE -",
)
MERGES = (
    "- M AEEMAECEAC ACECEEMAEA AECEEMAEAC AEMAECECEA ADEEMAEEAC",
    "AMA - DEEMAEEC ECEEMAEC CECEEMAE EMAECECE EEMAECEC",
    "AEEMEEEEA EEEEMEE - EEEAEMCEEEAEC CEEEAEMCEEEAE DEAEMDEACEEAE ECEAEEMACECEAEE",
    "AEEEEEMEA EEEMEEE DEEAEMCEEEAEE - EECEAEEMDECEAE EEEAEEMACEEAEC EEAEMCEEEAECE",
    "AEEEMEEEA EEEEEME AEEAEMDEACEEC EECEAEEMACECEAE - EAEEMDEEAECEE CEEAEMDEACEEA",
    "AEMEEEEEA EMEEEEE DEEAECEEMEAEE EEEAEEMDEEAEC EACEEMDEEACE - EEAECEEMEAECE",
    "AEEEEMEEA EEMEEEE ECEAEEMDECEAEE EEEAECEEMEAEC DEACEEAEMDEAE EAEMCEEEAECEE -",
)


class Reading(NamedTuple):
    tick: int
    site: int
    raw: str

    @property
    def tape(self):
        return TAPES[WORDS.index(int(self.raw[::-1], 2))]

    @property
    def empty(self):
        return self.raw[9] == self.raw[14] == "0"


def _local(table, i, j):
    return table[i].split()[j].strip("-").ljust(15, "I")


@lru_cache(maxsize=128)
def compile_map(table):
    """The exact 105-plate normalization used by Fifo.compile."""
    if len(table) != 7 or set(table)-set("0123456"):
        raise ValueError("a seven-word map has seven digits from 0 through 6")

    def build(f, j):
        if j == 7:
            return ""
        t = int(f[j])
        if f[j] in f[:j]:
            return _local(MERGES, j, t)+build(f, j+1)
        reduced = f.translate(str.maketrans(str(j)+str(t), str(t)+str(j)))
        return build(reduced, j+1)+_local(SWAPS, j, t)

    return tuple(ALPHABET.index(c) for c in build(table, 0))


def tag(rule):
    """The hardware crops overflow. The public program runner rejects such runs."""
    if set(rule)-set("01"):
        raise ValueError("each appendant must be a bit string")
    return "".join(str(TAPES.index((u[1:]+(rule if u.startswith("1") else ""))[:2]))
                   for u in TAPES)


def _check(tape, steps):
    if tape not in TAPES or steps < 0:
        raise ValueError("supply at most two bits and a nonnegative number of steps")


def _observe(row, windows, backend, flip=None):
    engine, raw = sample(row, windows, backend, flip=flip)
    return engine, [Reading(t, x, s) for (t, x, _), s in zip(windows, raw, strict=True)]


def _layout(tape, parts):
    west = burst.compile_parts(tuple(parts))
    return Row(west+f"{WORDS[TAPES.index(tape)]:015b}"[::-1], -len(west))


def machine(tape, tables, backend="auto"):
    """Run arbitrary seven-state maps. Stock and sample dates are input-independent."""
    _check(tape, 0)
    parts = []
    windows = [(0, 0, 15)]
    time = width = 0
    for table in tables:
        for index in compile_map(table):
            w, t, p = GATES[index]
            parts.append((w, t, p))
            time += t
            width += w
        windows.append((time, time-width, 15))
    return _observe(_layout(tape, parts), windows, backend)


def cyclic(tape, rules, steps, backend="auto"):
    """Run a cyclic tag system within capacity. Validate overflow from the observed heads."""
    _check(tape, steps)
    if not rules:
        raise ValueError("a cyclic program needs at least one rule")
    maps = tuple(map(tag, rules))
    engine, trace = machine(tape, (maps[i % len(maps)] for i in range(steps)), backend)
    for i, reading in enumerate(trace[:-1]):
        if reading.raw[9] == "1" and len(reading.tape)-1+len(rules[i % len(rules)]) > 2:
            raise ValueError(f"step {i} exceeds two-bit capacity")
    return engine, trace


def compact(steps=8, delay=0, backend="auto", *, edit=None, hold=0, signal=None, switch=False):
    """Replay Compact.generate and Compact.read, with optional causal interventions.

    signal=(resident, drive, gates, mask) enables the Watch entry.
    The sample at the edit date shows the record immediately before the flip.
    """
    if steps < 0 or delay < 0:
        raise ValueError("step and delay counts must be nonnegative")
    if edit is not None and (not 0 <= edit < steps or not 0 <= hold <= delay):
        raise ValueError("select a step and one of its transport boundaries")
    if switch and (edit is not None or signal is None):
        raise ValueError("the tick-41 switch needs the Watch entry and no second intervention")
    period = (GATES[5],)*delay+COMPACT
    parts = period*steps
    time = width = 0
    flip = None
    if signal is None:
        row = _layout("1", parts)
    else:
        resident, drive, gates, mask = signal
        if not 0 <= mask < 16:
            raise ValueError("the adapter needs a four-bit truth table")
        target = burst.compile_parts(((26, 15, ADAPTERS[mask]),)+parts)
        row = four.layout(resident, drive, target, gates)
        time, width = watch.ticks(len(gates)//4)+15, 26
        if switch:
            # The Watch contact begins at ray 0 in four.layout.
            flip = (41, watch.width(len(gates)//4)-60+41)
    windows = []
    for k in range(steps+1):
        for i in range(1 if k == steps else delay+1):
            windows.append((time+14*i, time-width-10*i, 15))
            if k == edit and i == hold:
                flip = (time+14*i, time-width-10*i+13)
        time += 34+14*delay
        width += 55+24*delay
    engine, trace = _observe(row, windows, backend, flip)
    if edit is not None and trace[edit*(delay+1)+hold].tape != "01":
        raise ValueError("a second-bit intervention needs a generated 01")
    return engine, trace


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--delay", type=int, default=0, help="transports before every compact step")
    parser.add_argument("--edit", type=int, help="flip the second slot during this zero-based step")
    parser.add_argument("--hold", type=int, default=0, help="transport number during the edit step")
    parser.add_argument("--signal", type=int, help="enter from Watch via this truth table (0..15)")
    parser.add_argument("--resident", type=int, default=0)
    parser.add_argument("--drive", type=int, default=1)
    parser.add_argument("--gates", default="222")
    parser.add_argument("--switch", action="store_true", help="flip the early Watch mark instead")
    parser.add_argument("--rules", nargs="+", help="use the full compiler. A dash denotes ε")
    parser.add_argument("--tape", default="1", help="input to the full compiler")
    args = parser.parse_args()
    if args.rules:
        if args.edit is not None or args.signal is not None or args.switch or args.delay:
            parser.error("the delayed and intervention options apply to the compact loop")
        source = ["" if r == "-" else r for r in args.rules]
        engine, trace = cyclic(args.tape, source, args.steps)
    else:
        start = None
        if args.signal is not None:
            start = (args.resident, args.drive, args.gates, args.signal)
        engine, trace = compact(args.steps, args.delay, edit=args.edit, hold=args.hold,
                                signal=start, switch=args.switch)
    print(engine)
    print("  tick    site  raw aperture     tape  empty")
    for i, r in enumerate(trace):
        flip = args.edit is not None and i == args.edit*(1+args.delay)+args.hold
        print(f"{r.tick:6} {r.site:7}  {r.raw}  {r.tape or 'ε':4}  {int(r.empty)}"
              +("  ← flip second slot now" if flip else ""))
