"""A cyclic tag exhaustion clock on two Rule 30 layouts.

The default raw layout copies the independently editable block bits.
The optional compact layout uses the Panel encoder. Both observers
watch site 2 at every tick, starting at time zero.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.flare_cut import compass_queue_flare_cut as cut
from research.compass_queue.flare_panel import compass_queue_flare_panel as panel
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", "0", "01"))
IDLE = "01111011111"


def natural(i):
    if type(i) is not int or i < 0:
        raise ValueError("expected a natural number")
    return i


def tape(d, defect=None):
    """A specimen with at most one zero among the editable bits."""
    m = 3*natural(d)+1
    if defect is not None and natural(defect) > m:
        raise ValueError("index outside the editable bits")
    bits = "".join("0" if j == defect else "1" for j in range(m+1))
    return "001"+"".join(b+"01" for b in bits[:-1])+bits[-1]


def family(word):
    """The exact domain of the exhaustion and time theorems."""
    return (len(binary(word)) % 9 == 7 and word.startswith("001")
            and all(word[j+1:j+3] == "01" for j in range(3, len(word)-1, 3))
            and word[3::3].count("0") <= 1)


@dataclass(frozen=True)
class Geometry:
    d: int
    compact: bool = False

    def __post_init__(self):
        natural(self.d)

    @property
    def stride(self):
        return 286 if self.compact else 572

    @property
    def shift(self):
        return (self.stride//2)*(3+7*self.d)

    @property
    def pin(self):
        return 10+self.shift

    def stamp(self, j):
        """Fixed source/observation correspondence, independent of the input bits."""
        return self.stride*(natural(j)//3)+39*(j % 3)

    def trial(self, k):
        return 24+self.stride*natural(k)

    def cell(self, i):
        if self.compact or natural(i) > 3*self.d+1:
            raise ValueError("expected a raw layout and an editable bit index")
        return self.shift+cut.slot(3*self.d+2, i+1)


def install(word, *, compact=False):
    """The installation reads only the original word and its length."""
    g = Geometry(len(binary(word))//9, compact)
    x = (panel.board if compact else cut.board)(word)
    return Row(x.data, x.start+g.shift, x.left, x.right)


@dataclass(frozen=True)
class Trial:
    k: int
    tick: int
    queue: str
    pin: int
    written_index: int | None


@dataclass(frozen=True)
class Trace:
    column: str
    first_lost: int | None
    first_empty: int | None
    trials: tuple[Trial, ...]
    edit: tuple[int, int] | None


def replay(word, *, compact=False, edit=None, through=None, backend="auto"):
    """Run the CA first. Audit the observed bits against an independent CTS run.

    The observed prefix length is common at a given width. An optional
    diagnostic edit follows the natural reading at one selected trial.
    """
    if not family(word):
        raise ValueError("word outside the one-defect family")
    g = Geometry(len(word)//9, compact)
    flip = None if edit is None else (g.trial(edit), g.pin)
    if through is None:
        through = g.stamp(5*len(word))+11
        if flip:
            through = max(through, flip[0]+2*g.shift+26)
    natural(through)
    if flip and through <= flip[0]:
        raise ValueError("the diagnostic edit must precede the end of the scan")
    row = install(word, compact=compact)
    windows = ((t, 2, 1) for t in range(through+1))
    column = "".join(sample(row, windows, backend, flip=flip)[1])
    lost = first_break(column)
    pos = column.find("00")
    if (None if pos < 0 else pos+1) != lost:
        raise AssertionError("first pair and missing high disagree")

    # Independent physical probe. Never used to select the observed ticks.
    count = max(0, (through-24)//g.stride+1)
    probes = [(t, g.pin, 1) for k in range(count) for t in (g.trial(k)-1, g.trial(k))]
    readings = iter(sample(row, probes, backend, flip=flip)[1]) if probes else iter(())
    seen, written, enabled, empty = [], "", True, None
    for j, (p, queue) in enumerate(PROGRAM.states(word, max(3*count, 5*len(word)))):
        if not queue:
            empty = j
            break
        if queue != (word+written)[j:]:
            raise AssertionError("cyclic tag accounting")
        if p == 1 and enabled and j//3 < count:
            k = j//3
            old, bit = int(next(readings)), int(next(readings))
            if old != 0 or bit == int(queue[0]):
                raise AssertionError(("incorrect head", k, bit, queue))
            idx = None if j < len(word) else j-len(word)
            if idx is not None and written[idx] != queue[0]:
                raise AssertionError(("bad write", k, idx))
            seen.append(Trial(k, g.trial(k), queue, bit, idx))
            if not bit or edit == k:
                enabled = False
        if queue[0] == "1":
            written += PROGRAM.rules[p]
    if flip:
        if not seen or seen[-1].k != edit:
            raise ValueError("edit requested after the first active trial")
        expected = flip[0]+15+2*g.shift if seen[-1].pin else None
    else:
        expected = None if empty is None else g.stamp(empty)
    if expected is not None and expected > through:
        expected = None
    stop = through+1 if expected is None else expected
    if lost != expected or column[:stop] != (IDLE*(stop//11+1))[:stop]:
        raise AssertionError(("clock", lost, expected))
    return Trace(column, lost, empty, tuple(seen), flip)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--edit", type=int, help="zero-based stationary trial index")
    parser.add_argument("--through", type=int)
    args = parser.parse_args()
    out = replay(args.word, compact=args.compact, edit=args.edit, through=args.through)
    print("stationary pin", Geometry(len(args.word)//9, args.compact).pin)
    print("trials", len(out.trials), "edit", out.edit)
    if out.trials:
        print("last tested", out.trials[-1])
    print("unedited source exhaustion", out.first_empty)
    print("site 2 first missing high", out.first_lost, "searched through", len(out.column)-1)
