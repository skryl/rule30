"""Replay a single high alarm at one site selected by the date alone."""

from argparse import ArgumentParser

from research.penta_toll_swift.reach.penta_toll_swift_reach import board
from research.penta_toll_swift.stream.penta_toll_swift_stream import advance, packed, seed


def radius(epoch):
    return max(epoch-3, 0)//4


def duration(epoch):
    return 2*radius(epoch)+2


def watch(tick):
    if tick < 0:
        raise ValueError("nonnegative tick required")
    e = tick.bit_length()-1
    if e >= 3:
        start = 1 << e
        if tick-start < duration(e):
            return start-2*radius(e)+(tick-start) % 2
    return tick+4


def first(slot):
    if slot < 0:
        raise ValueError("nonnegative slot required")
    m = (slot+3)//4
    return (1 << (4*m+3))+2*((slot+1)//2-m)


def restored(word, epoch):
    """Use the proved exact return of the prefix at time 2**epoch."""
    if epoch < 3:
        raise ValueError("the first test is at epoch three")
    m = radius(epoch)
    width = 4*m+1
    state = packed(word, width)
    values = []
    for u in range(duration(epoch)):
        values.append(str((state >> (3+2*m+u-u%2)) & 1))
        state = advance(state, 1, width)
    return "".join(values)


def direct(row, through, *, shift=0, flip=None):
    """No periodic shortcuts. A diagnostic flip takes effect after that tick."""
    if through < 0 or shift < 0 or row.left != "0" or row.right != "0" or row.start+len(row.data) != 4:
        raise ValueError("nonnegative dates and patch ending at site three with blank tails required")
    width = max(1, (through+shift).bit_length())
    state = int(row.data, 2)
    reports = []
    for tick in range(through+1):
        slot = tick+shift-watch(tick+shift)
        if slot >= -3 and (state >> (3+slot)) & 1:
            reports.append(tick)
        if flip is not None and tick == flip[0]:
            index = 3+tick-flip[1]
            if index < 0:
                raise ValueError("diagnostic must stay on or west of the right edge")
            if index < width+3:
                state ^= 1 << index
        state = advance(state, 1, width)
    return tuple(reports)


def seven(through):
    positive, negative = board(1, 1), board(0, 1)
    return (direct(positive, through, shift=3), direct(negative, through, shift=3),
            direct(positive, through, shift=3, flip=(1, -1)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="00001", help="literal cells from site zero west")
    parser.add_argument("--last", type=int, default=11, help="last epoch, starting at three")
    parser.add_argument("--direct", action="store_true", help="also run every tick through the last epoch")
    parser.add_argument("--flip-at", type=int, help="one diagnostic on the leading ray in the direct replay")
    parser.add_argument("--seven", action="store_true", help="run the two counter inputs and one isolated change")
    args = parser.parse_args()
    if args.last < 3:
        parser.error("choose an epoch of at least three")
    through = (1 << args.last)+duration(args.last)-1
    if args.seven:
        for name, result in zip(("1101111", "1100111", "1101111 with tick-one comparison"),
                                seven(through)):
            print(name, "reports", result)
        return
    try:
        row = seed(args.word)
        slot = args.word.find("1")
        print("First nonempty pair begins at", first(slot) if slot >= 0 else "no date")
        print("Epoch   Start tick   Input cells tested   Raw samples")
        reports = []
        for e in range(3, args.last+1):
            values = restored(args.word, e)
            print(f"{e:5}  {1 << e:11}  {4*radius(e)+1:19}   {values}")
            reports.extend((1 << e)+u for u, bit in enumerate(values) if bit == "1")
        if args.direct or args.flip_at is not None:
            simulated = direct(row, through)
            if simulated != tuple(reports):
                raise RuntimeError("direct trajectory disagrees with restored prefixes")
            print("Direct reports", simulated)
        if args.flip_at is not None:
            t = args.flip_at
            if slot < 0 or not 0 <= t < first(slot) or t >= through:
                raise ValueError("choose a nonempty leading ray and an earlier diagnostic tick")
            print("Diagnostic reports", direct(row, through, flip=(t, t-slot)))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
