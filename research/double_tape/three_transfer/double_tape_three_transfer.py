"""One stationary two-counter branch on two arbitrary fresh binary words."""

from dataclasses import dataclass

from research.double_tape.three_tandem.double_tape_three_tandem import Run, limbs, replay


@dataclass(frozen=True)
class Transfer:
    x: Run
    y: Run

    @property
    def request(self):
        return sum(self.y.entries[0].enable)

    @property
    def date(self):
        return self.y.board.ticks[-1]

    def hits(self, through=None, backend="auto"):
        return self.y.hits(through, backend=backend)


def transfer(x, y, *, width_x=None, width_y=None, state=2, edit=None,
             full=True, backend="auto"):
    """Supply literal X,Y, never the transfer amount. The default widths
    are whole bytes. Use a complemented Y to turn the second debit into
    an increment. An optional edit=(digit, 1 or 2) flips one X write.
    """
    if width_x is None:
        width_x = max(1, (x.bit_length()+7)//8)*8
    if width_y is None:
        width_y = max(1, (y.bit_length()+7)//8)*8
    if edit is not None and not 0 <= edit[0] < width_x:
        raise ValueError("only X digits may be edited")
    left = limbs(width_x, x)
    right = limbs(width_y, y)
    r = replay(left+right, state, edit=edit, full=full, rotate=True, backend=backend)
    a = Run(r.board, r.entries[:len(left)], r.flip)
    b = Run(r.board, r.entries[len(left):], r.flip)
    if a.entries[-1].after != b.entries[0].before:
        raise AssertionError("lost the returned station control")
    return Transfer(a, b)


if __name__ == "__main__":
    for edit in (None, (0, 1), (8, 2)):
        h = transfer(1, 1, width_x=9, edit=edit)
        print(edit, h.request, h.y.word("output"), h.hits())
