"""Independent light-cone checks of the funnel and common shuttle return."""

from itertools import product
import unittest

from research.general.orbits.orbits import sample
from research.quad.funnel import quad_funnel as f
from research.quad.shuttle import quad_shuttle as s
from research.quad.shuttle_join import quad_shuttle_join as j
from research.general.rule30.rule30 import Row


def initial(controller, word, width):
    """Crop the verified left prefix, excluding its unused end bit."""
    value = (controller >> 1) | (word << width)
    return Row(format(value, f'0{width}b')[::-1], 1 - width)


class FunnelTests(unittest.TestCase):
    def test_ordinary_and_single_edits(self):
        ctrl = f.controller(3)
        for p, a, b in product((0, 1), repeat=3):
            x = initial(ctrl, f.word(p, a, b), 3*f.PERIOD)
            u = (a, b)[p]
            for edit in (None, (341, 17+p), (346, 15)):
                w = u ^ (edit is not None)
                z = (a, b)[w]
                points = [(341, 16, p), (341, 17+p, p ^ u),
                          (346, 15, 1-u if edit and edit[0] == 341 else u),
                          (368, 1, w), (709, 16, w), (709, 17+w, z ^ w),
                          (714, 15, z), (736, 1, z), (1077, 16, z)]
                _, bits = sample(x, [(t, i, 1) for t, i, _ in points], flip=edit)
                self.assertEqual(bits, [str(v) for _, _, v in points])

    def test_whole_word(self):
        # The reference row evolves without a call to any of the instruction
        # functions. Check all bits up to and including a blank after the end.
        ctrl = f.controller(5)
        for a in (0, 1, 7, 0xA60D, (1 << 300) + 27):
            x = initial(ctrl, a, 5*f.PERIOD)
            windows = []
            expected = []
            for k in range(5):
                for start, i, v in [(341, 16, f.outbound(a)), (346, 15, f.fold(f.outbound(a))),
                                    (368, 1, f.advance(a))]:
                    windows.append((k*f.PERIOD + start, i, v.bit_length()+1))
                    expected.append(f'0{v:b}'[::-1] if v else '0')
                a = f.advance(a)
            self.assertEqual(sample(x, windows)[1], expected)

    def test_clock(self):
        for p, a, b in product((0, 1), repeat=3):
            f.replay(p, a, b)
            for d in (0, 1):
                f.replay(p, a, b, source=d)
                f.replay(p, a, b, record=d)

    def test_archive(self):
        for schedule in ('......', '0b.1a.', '..1a1b'):
            start = f.word(1, 0, 1)
            words = f.mixed(start, schedule)
            for age, old in enumerate(reversed(words)):
                self.assertEqual(f.recover(words[-1], age), old)
        for n, d in ((0, 0), (1, 1), (2, 7)):
            old = (1 << 132) + 778
            value = old
            for age in range(1, 4):
                value = f.advance(value, n, d)
                self.assertEqual(f.recover(value, age, n, d), old)

    def test_injective_tail(self):
        for a in (0, 65, 0xe001, 1 << 47):
            for depth in (0, 3, 12, 124):
                for n, d in ((0, 0), (1, 0), (1, 1), (3, 5)):
                    u = f.advance(a, n, d)
                    v = f.advance(a ^ (1 << depth), n, d)
                    self.assertEqual((u^v).bit_length()-1, depth+206+162*n+9*d)


class JoinedShuttleTests(unittest.TestCase):
    def test_common(self):
        # Three cycles give all the left context for the common return.
        ctrl = s.controller(3)
        for p, q, a, b in product((0, 1), repeat=4):
            x = initial(ctrl, j.word(p, q, a, b), 3*s.PERIOD)
            c = 1 - (p | q)
            for edit in (None, (1393, 43), (3036, 30) if c else (2181, 58)):
                sel = c ^ (edit == (1393, 43))
                raw = (a, b)[sel]
                v = raw ^ (edit is not None and edit[0] != 1393)
                points = [(767, 29, c), (1393, 43, c), (1459, 1, sel), (2181, 57, sel),
                          (3036, 30, 1-b) if sel else (2181, 58, a),
                          (3037, 29, v), (3081, 1, v), (3663, 43, v),
                          (3729, 1, v), (4451, 57, v)]
                _, bits = sample(x, [(t, i, 1) for t, i, _ in points], flip=edit)
                self.assertEqual(bits, [str(value) for _, _, value in points])


if __name__ == '__main__':
    unittest.main()
