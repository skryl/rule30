"""Phase-free Chime detector. The only observation is a binary column."""
from argparse import ArgumentParser

from research.hidden_tile.oak_detector.hidden_tile_oak_detector import wave
from research.general.rule30.rule30 import binary

WIDTH = 149218
TAPS = {0: 0, 149217: 0, 60562: 0, 60590: 0, 60599: 0}
TAPS.update((53+101*i+{1: 1, 2: 3, 3: 5}.get(i, 0), int(i != 2)) for i in range(272))


def reports(column):
    """Yield completion ticks, including overlaps. Test all starts in parallel."""
    binary(column)
    if len(column) < WIDTH:
        return
    bits = int(column[::-1], 2)
    live = (1 << (len(column)-WIDTH+1))-1
    for k, b in TAPS.items():
        live &= (bits >> k) if b else ~(bits >> k)
        if not live:
            return
    while live:
        low = live & -live
        yield low.bit_length()+WIDTH-2
        live ^= low


def certificate():
    """Reproduce the three packed certificate tables in QuickChimeGap."""
    placements = (27438, 27445, 27448, 27450, 27459, 27460, 27461, 27463, 27475, 27483, 27485, 27486, 27488, 27491, 27492)
    masks = []
    for j in range(268):
        i = 27432+j if j < 224 else 149173+j-224
        goal = wave(True, 48+i if i < 149173 else i-149173)
        masks.append(sum(1 << a for a, d in enumerate(placements)
                         if not 0 <= i-d <= 121714 or wave(False, i-d) == goal))
    classes = sorted(m for m in set(masks) if not any(m != y and m & y == y for y in masks))
    assert len(classes) == 70 and all(x & y for x in classes for y in classes)
    index = [next(j for j, c in enumerate(classes) if v & c == c) for v in masks]

    def pack(items, size):
        return hex(sum(x << (size*j) for j, x in enumerate(items)))
    return pack([d-27432 for d in placements], 7), pack(classes, 15), pack(index, 7)


if __name__ == "__main__":
    from research.tempo.field_carry_chime.compass_bell_crest_tempo_field_carry_chime import replay
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("turns", type=int)
    parser.add_argument("--twin", action="store_true")
    parser.add_argument("--edit", type=int, nargs=3, metavar=("TURN", "FIRST", "SECOND"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    r = replay(args.word, args.turns, use_twin=args.twin, edit=args.edit, backend=args.backend)
    heard = tuple(reports(r.column))
    assert heard == tuple(u-31291 for u in r.reports)
    if not args.edit:
        assert heard == tuple(t+8127 for t in r.marks)
    print(f"{r.backend} · {len(r.column)} samples from site -8720")
    print("Faster reports", heard)
    print("Original reports", r.reports)
