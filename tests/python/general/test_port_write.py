from itertools import product
from random import Random
import unittest

from research.general.orbits.orbits import EXE, sample
from research.general.port_write.port_write import (Card, GATE, bits, coast, compare, compile_left, decode, finite,
                        gate_run, initial, integer, periodic, repeat, replay, size, trace)


class PortWriteTests(unittest.TestCase):
    def test_inverse(self):
        for m in range(9):
            for t in [0, 1, 2, 7, 14]:
                for x in range(1 << m):
                    self.assertEqual(decode(coast(x, t), m, t), x)

    def test_mixed_blocks(self):
        g = Random(1707)
        for _ in range(25):
            cards = [Card(g.randrange(5), g.randrange(2), g.randrange(2),
                          bits(g.randrange(128), g.randrange(8))) for _ in range(6)]
            data = bits(g.randrange(512), 9)
            _, records = replay(cards, (), data, backend="python")
            self.assertEqual(records[-1].width, 9+sum(size(cards)))
            for c, v in zip(cards, records):
                self.assertEqual(bits(v.memory, c.width), c.word+str(v.answer))
        self.assertEqual(finite([], "0110").start, 1)

    def test_common_background(self):
        cards = [Card(0, 1, 0, "001"), Card(2, 1, 1, "1111101"), Card(1, 0)]
        rows = [finite(cards, data) for data in ["", "01", "11111100011"]]
        for r in rows:
            self.assertEqual(r.left, rows[0].left)
            self.assertEqual(r.data[:1-r.start], rows[0].data)
            self.assertEqual(len(r.left), 28)
            self.assertEqual(r.right, "0")
        self.assertEqual(list(trace(cards[:1], "1"))[0].answer, 0)

    def test_cyclic(self):
        for prefix in [(), (Card(1, 1, 1, "01"),)]:
            for loop in [(Card(0, 1),), (Card(2, 0, 0, "101"),),
                         (Card(1, 1), Card(1, 0, 1, "00"))]:
                low, cycle = periodic(prefix, loop)
                self.assertTrue(cycle)
                left = low + cycle*3
                self.assertEqual(compile_left(prefix+loop*len(left), [0]*len(left)), left)
                replay(prefix, loop, "1011", 5, backend="python")

    def test_literal_clock(self):
        # Old words return in parallel with later operations.
        p = (Card(1, 1),)
        row = repeat([], p, "101")
        for k in range(3):
            t, m = 2*k, 3+3*k
            period = 2 << (m-3)
            _, words = sample(row, [(t+n*period, 1-k+n*period, m)
                                    for n in range(3)])
            self.assertEqual(len(set(words)), 1)

    def test_every_input(self):
        for r, s, t in product("01", repeat=3):
            for w in ("", "1011001", "1"*36):
                data = initial(r+s+t, w)
                _, words = gate_run(data, 40)
                self.assertEqual(words[1][0], str(int(r+s+t != "101")))
                self.assertEqual(integer(data) >> 9, integer(w))
        low, loop = periodic((), GATE)
        self.assertEqual((len(low), loop), (122, "1111000001000"))

    def test_intervention(self):
        _, original = gate_run(initial(), 32)
        for k in [0, 4, 8, 12, 18]:
            for index in [0, 6, 8]:
                _, edited = gate_run(initial(), 32, flip=(k, index))
                self.assertEqual(original[:k+1], edited[:k+1])
                self.assertEqual(original[k+1][0]+edited[k+1][0], "01")

    def test_distant(self):
        self.assertEqual(compare(64, 16)[1], None)
        self.assertEqual(compare(64, 17)[1:], (17, ("111111000", "111111001")))
        self.assertEqual(compare(256, 95)[1:], (95, ("111111001", "111111000")))

    @unittest.skipUnless(EXE.is_file(), "needs native orbit runner")
    def test_long_orbit(self):
        self.assertEqual(compare(16384, 7434)[1:], (7434, ("111111001", "111111000")))
        _, diag = gate_run(initial(), 7434, flip=(7433, 8))
        self.assertEqual(diag[-1][0], "1")

    def test_invalid(self):
        for f, args in [(Card, (-1, 1)), (Card, (3, 2)), (initial, ("1011",)),
                        (decode, (4, 2, 2)), (replay, ([], [], "1", -1)),
                        (repeat, ([], [], "1")), (compare, (7, 15)),
                        (gate_run, ("0", 12)), (gate_run, (initial(), -2))]:
            with self.assertRaises(ValueError):
                f(*args)
        for bad in [(0, 1), (3, 8), (1, 0)]:
            with self.assertRaises(ValueError):
                gate_run(initial(), 3, flip=bad)


    def test_self_timed_snapshot(self):
        from research.general.port_write.port_write import frame, unpack, update
        for s in ("101", "000", "010", "111"):
            for p in ("", "0", "10", "100111100", "000001" * 4):
                data = frame(s, p)
                x = integer(data)
                for k in range(6):
                    self.assertEqual(x.bit_length(), len(p)+11+16*k)
                    self.assertEqual(unpack(x), (k, s, p))
                    x = update(x)
                _, recovered = sample(repeat((), GATE, data), [(84, -11, len(p)+107)])
                self.assertEqual(integer(recovered[0]), x)
                self.assertEqual(unpack(x), (6, s, p))
        for x in [0, 1, -1, 0x123456]:
            with self.assertRaises(ValueError):
                unpack(x)

    def test_arithmetic(self):
        from research.general.port_write.port_write import update
        for x in range(8192):
            self.assertEqual(update(x), GATE[1].fire(GATE[0].fire(x)[2])[2])
