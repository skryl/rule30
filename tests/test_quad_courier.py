"""Literal marker transfer, causal use and fixed backgrounds."""

import itertools
import random
import unittest

from research.general.orbits.orbits import cone, sample
from research.quad.courier import quad_courier as c
from research.general.rule30.rule30 import Row


class CourierTests(unittest.TestCase):
    def test_unique_encodings(self):
        codes = [
            0x651C13B873EE, 0xA29B4447F9B4, 0x28F0443F89A7, 0xF6D408ED1A86,
            0x51BA628DFD3F, 0x83E03DE0298E, 0x02AEEBCA76E4, 0xC76590C0C081,
        ]
        self.assertEqual([c.instruction(f'{k:03b}') for k in range(8)], codes)
        self.assertEqual(c.trigger(0, 0), 0x3D67FB833E24)
        self.assertEqual(len(c.road(0)), 12926)
        with self.assertRaises(ValueError):
            c.initial('0001', 0, 1)

    def test_input_isolation(self):
        for bits in ('', '101', '011001', '101'*7):
            j = c.origin(len(c.program(bits)))
            x = c.initial(bits, 0, 0)
            self.assertEqual(x.start + len(x.data), j+48)
            self.assertEqual(cone(x, x.start-c.PERIOD, x.start),
                             ''.join(c.road(0)[(-i-1) % c.PERIOD]
                                     for i in range(x.start-c.PERIOD, x.start)))
            for a, b in itertools.product((0, 1), repeat=2):
                y = c.initial(bits, a, b)
                self.assertEqual(y.left, x.left)
                self.assertEqual(y.right, '0')
                self.assertEqual((y[j+46], y[j+47]), (a, b))
                self.assertEqual(x.data[:-2], y.data[:-2])

    def test_arbitrary_upper_material(self):
        rng = random.Random(502)
        for op, q in itertools.product((f'{v:03b}' for v in range(8)), (0, 1)):
            extra = c.word(rng.getrandbits(900), 900)
            x = Row(c.word(c.instruction(op), 48)+c.word(c.marker(q), 46)+extra)
            bias, block, d = map(int, op)
            z = c.evaluate(op, q)
            windows = [(31, 31+47, 3), (32, 32+45, 3), (33, 33, 46)]
            self.assertEqual(sample(x, windows)[1],
                             [f'{d}0{q}', f'{bias}{block}{d ^ q}', c.word(c.marker(z), 46)])
            y = Row(c.tile(0)+c.word(c.marker(q), 46)+extra)
            self.assertEqual(sample(y, [(424, 424, 46)])[1], [c.word(c.marker(q), 46)])

    def test_unedited_runs(self):
        for a, b in itertools.product((0, 1), repeat=2):
            bits = '100001101000011111110010'
            _, registers, copies = c.replay(bits, a, b, 10)
            q = 1 ^ (a | b)
            truth = str(q)
            for op in c.program(bits):
                q = c.evaluate(op, q)
                truth += str(q)
            self.assertEqual(registers, truth)
            self.assertEqual(copies, str(q)*10)

    def test_written_bit_drives_remaining_program(self):
        # Diagnostic only. Replace one literal after it is sampled, then
        # check every later marker and the periodic continuation.
        bits = '101100001000100'
        ops = c.program(bits)
        for a, b in ((0, 0), (1, 0)):
            x = c.initial(bits, a, b)
            t, j = 1, c.origin(len(ops))
            q = 1 ^ (a | b)
            windows, flags = [], []
            for op in ops:
                windows.append((t, t+j, 46))
                flags.append(q)
                q = c.evaluate(op, q)
                t += 33
                j -= 48
            for _ in range(4):
                windows.append((t, t+j, 46))
                flags.append(q)
                t += 424
                j -= 562
            for pos in range(len(ops)):
                flip = 33+33*pos, c.origin(len(ops))+32-15*pos
                actual = sample(x, windows, flip=flip)[1]
                expected = [c.word(c.marker(bit ^ int(i > pos)), 46)
                            for i, bit in enumerate(flags)]
                self.assertEqual(actual, expected)

    def test_single_bit_on_the_track(self):
        # A diagnostic flip at a regenerated boundary propagates alone.
        ops = c.program('001')
        x = c.initial('001', 0, 0)
        j = c.origin(len(ops))-48*len(ops)
        t = 1+33*len(ops)
        windows = [(t+424*i, t+j-138*i, 46) for i in range(8)]
        edited = sample(x, windows, flip=(t+424, t+j-138+45))[1]
        self.assertEqual(edited, [c.word(c.marker(int(i > 1)), 46) for i in range(8)])


if __name__ == '__main__':
    unittest.main()
