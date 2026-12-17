from itertools import product
from unittest import TestCase

from research.compass.gray.compass_gray import Words, compare, gate, read, replay, state
from research.compass.tally.compass_tally import Board, depth, rank
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class TestCompassGray(TestCase):
    def test_words(self):
        for x, y in product(range(32), repeat=2):
            u = Words(x, y)
            n = u.index()
            self.assertEqual(state(n), u)
            self.assertEqual(state(n+1), u.step())
            self.assertEqual(u.step().index(), n+1)
        for n in range(4096):
            j = depth(n)
            mid = n+(1 << j)
            changed = [i for i in range(14) if state(n).bit(i) != state(mid).bit(i)]
            self.assertEqual(changed, [j-1, j] if j else [j])
            self.assertEqual(state(mid+1).bit(j+1),
                             state(n).bit(j+1) ^ state(n+1).bit(j))

    def test_operands(self):
        for x, y, j in product(range(2), range(2), range(6)):
            m = x+2*((x ^ y)+2*5)
            n = (1 << j)*(2*m+1)-1
            self.assertEqual((depth(n), state(n).bit(j), state(n).bit(j+1)), (j, x, y))
            self.assertEqual(n >> (j+3), 5)

    def test_raw(self):
        for data in words(2):
            q = Board(0, data)
            _, log = replay(Words(0, 0), 8, data)
            for n, event in enumerate(log):
                self.assertEqual(event.tick, (rank(n)-rank(0))*q.P)
                self.assertEqual(event.inputs, state(n))
                self.assertEqual(event.selected, depth(n))
                self.assertEqual(event.output, state(n+1))
        self.assertGreater(gate(Board(0, "10"), 1).delay, 1)

    def test_receiver(self):
        # Replace just the selector pair by its opposite on comparison rows.
        q = Board(0, "10")
        for n in range(8):
            initial = q.encode(q.cap(), n)
            for j in range(depth(n)+1):
                g = gate(q, j)
                pos = g.selector-initial.start
                pair = str(1-initial[g.selector])*2
                other = Row(initial.data[:pos]+pair+initial.data[pos+2:], initial.start)
                window = [(g.delay, g.delay+g.target, 1)]
                _, (a,) = sample(initial, window)
                _, (b,) = sample(other, window)
                self.assertNotEqual(a, b)
                self.assertEqual(int(a), initial[g.target] ^ int(j == depth(n)))

    def test_diagnostic(self):
        for n in (0, 1, 2, 3, 5, 6, 7):
            u = state(n)
            _, out = compare(u, "10")
            self.assertEqual(out.returned, u.step().bit(depth(n)))
            self.assertNotEqual(out.ordinary_stop, out.edited_stop)
        _, result = compare(Words(2, 0), "10")
        self.assertEqual((result.edit, result.launch), ((1, -11), 25088))

    def test_whole_patch(self):
        q = Board(0, "1")
        for n in range(5):
            x = q.encode(q.cap(), n, "python")
            expected = q.encode(q.cap(), n+1, "python")
            duration = q.P*(4*n+7)
            _, (raw,) = sample(x, [(duration, duration+expected.start-1,
                                   len(expected.data)+2)], "python")
            self.assertEqual(raw, "0"+expected.data+"0")
            self.assertEqual(read(expected, 1, 3), (state(n+1), "1"))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Words(0, -1)
        with self.assertRaises(ValueError):
            gate(Board(0), -1)
        with self.assertRaises(ValueError):
            replay(Words(1, 0), 0)
