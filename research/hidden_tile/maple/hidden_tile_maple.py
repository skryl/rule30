"""A generated Queue mark or miss selects a literal entry for the next job."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import bits
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_column.compass_queue_flare_column import clock_break, watch
from research.hidden_tile.cedar.hidden_tile_cedar import _stage, profile
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.spruce.hidden_tile_spruce import band
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PERIOD = 12965
STRIDE = 8695
LIFT = 8642
LEFT = "".join(bit(46-i) for i in range(143))


def parse(word):
    if len(binary(word)) % 2 != 1:
        raise ValueError("expected initial bit followed by zero or more pairs")
    return int(word[0]), [word[i:i+2] for i in range(1, len(word), 2)]


def load(word):
    """Backward installation uses only the card count and literal entries."""
    s, cards = parse(word)
    k = len(cards)
    address = 285+112411*k
    data = "".join(bit(37+i-address) for i in range(9+PERIOD*k, address))
    data += f"{9937:017b}"[::-1]
    for c in reversed(cards):
        body = _stage(data, 0)
        # Each inverse pads its western edge. The retained suffix follows
        # from the destination to the east and needs none of this padding.
        data = _inverse(body, 7, "0003030".ljust(17, "0"))[3*PERIOD:]+bits(c)
    if len(data)+1 != 294+121106*k:
        raise AssertionError("incorrect patch size")
    return Row(data+str(s), 9, LEFT)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    selectors: str
    tapes: str
    flips: tuple[tuple[int, int], ...]
    through: int
    pair: int | None
    first_break: int | None
    echo: int | None


def replay(word, backend="auto", veto=None, short=False):
    s, cards = parse(word)
    k = len(cards)
    if veto is not None and (not 0 <= veto[0] < k or veto[1] not in ("writer", "child")):
        raise ValueError("expected a writer or child index in the replay")
    row = load(word)
    flips = ()
    states, tapes = str(s), ""
    j = 302+121106*k
    windows, expected = [(0, j, 1)], [states]
    for i, card in enumerate(cards):
        t, p = PERIOD*i, j-STRIDE*i
        h = p-8696
        b = int(card[s])
        tapes += str(b)
        windows += [(t, p-14, 15), (t+7, p-7, 1)]
        expected += [bits(card)+str(s), str(b)]
        t += LIFT
        windows += [(t, h, 4340), (t, h+730, 12), (t, h+738, 1), (t+1, h+743, 1)]
        expected += [profile(b), band(5+2*b, 6), str(b), "1"]
        if veto is not None and veto[0] == i:
            if not b:
                raise ValueError("select an occupied writer and generated child")
            flips = ((t, h+738),) if veto[1] == "writer" else ((t+98, h+831),)
        if not b:
            windows += [(t+6, h+736, 12), (t+7, h+749, 1)]
            expected += [band(8, 6), "1"]
        if b and veto != (i, "writer"):
            windows.append((t+98, h+821, 19))
            expected.append(band(56, 9))
        windows.append((t+98, h+831, 1))
        expected.append(str(int(b and veto != (i, "writer"))))
        if b and veto != (i, "writer"):
            windows.append((t+99, h+841, 1))
            expected.append("1")
        s = int(b and (veto is None or veto[0] != i))
        states += str(s)
        windows.append((t+4323, h+1, 1))
        expected.append(str(s))
    windows.append((PERIOD*k, j-STRIDE*k-17, 18))
    expected.append(f"{9937:017b}"[::-1]+str(s))
    name, values = sample(row, windows, backend, flips=flips)
    for w, want, observed in zip(windows, expected, values):
        if observed != want:
            u = next(m for m, (a, b) in enumerate(zip(want, observed)) if a != b)
            raise AssertionError(("incorrect physical bit", w, w[1]+u, want[u], observed[u]))
    end = PERIOD*k
    pair = lost = echo = None
    if not short:
        date = 600+237787*k
        end = date+22
        _, rows = sample(row, ((t, -2, 5) for t in range(end+1)), name, flips=flips)
        pair = watch(line[4] for line in rows)
        lost = clock_break(line[4] for line in rows)
        echo = next((t for t, line in enumerate(rows) if line[:4] == "0011"), None)
        want = (date, (date, "1", "0"), date+1) if s else (None, None, None)
        if (pair, lost, echo) != want:
            raise AssertionError(("incorrect alarm", pair, lost, echo, want))
    return Result(name, len(row.data), states, tapes, flips, end, pair,
                  lost[0] if lost else None, echo)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", help="initial bit followed by two entries per card")
    p.add_argument("--backend", default="auto")
    p.add_argument("--short", action="store_true", help="stop at the terminal contact")
    p.add_argument("--veto", nargs=2, metavar=("INDEX", "CONTACT"))
    args = p.parse_args()
    if args.veto:
        args.veto = (int(args.veto[0]), args.veto[1])
    print(replay(**vars(args)))
