"""Input-independent gates for the periodic counter machine."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_flow as flow
from research.bobbin.relay.bobbin_relay_rail_count import load
from research.bobbin.relay.bobbin_relay_rail_growth import PULSE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class FlowTest(unittest.TestCase):
    def test_two_independent_encoders(self):
        a, b, c = flow.machine(2, 3), flow.machine(2, 4), flow.machine(3, 3)
        self.assertEqual(a.left, b.left)
        self.assertNotEqual(a.left, c.left)
        self.assertEqual(a.data, c.data)
        self.assertNotEqual(a.data, b.data)
        self.assertEqual((a.start, a.right, len(a.left)), (408, "0", 75510))
        self.assertEqual(len(flow.data(500)), 11779)
        self.assertEqual(len(flow.data(501)), 14711)

    def test_pulse_preserves_every_preset(self):
        for d in (0, 1, 2, 5):
            for positive in (False, True):
                word = flow.block(d, positive)
                self.assertEqual(len(word), 21796+1687*d)
                x = int(word, 2)
                self.assertEqual(load(PULSE, x) % (1 << len(word)), x)

    def test_fixed_offsets(self):
        self.assertEqual(flow.gate(2, 2), (34290, -15642))
        self.assertEqual(flow.answer(2, 2), (35070, -15982))
        self.assertEqual(flow.lag_bit(2, 2, 1), (52200, -24022))
        for d in (1, 2, 7):
            self.assertEqual(flow.lag_bit(d, 0, 0), (780, 68))

    def test_report(self):
        for d, i in [(1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
                     (3, 1), (3, 2), (3, 3), (3, 4)]:
            with self.subTest(d=d, i=i):
                _, out = flow.divide(flow.machine(d, i), d)
                self.assertEqual(out.trigger.high, i % d == 0)
                self.assertEqual(out.trigger.stage, i+(i+d-1)//d)
                self.assertEqual(out.lag, (-i) % d)
                self.assertEqual((out.quotient, out.remainder), divmod(i, d))

    def test_indefinite_clock(self):
        _, visits = flow.scan(flow.machine(2, 1), 2, 7, 1)
        self.assertEqual(visits, ((1, 2, 0), (2, 2, 1), (2, 2, 1),
                                  (2, 3, 0), (3, 3, 1), (3, 3, 1), (3, 4, 0)))

    def test_mixed_program(self):
        # Six variable records and a periodic tail. The signs follow the
        # preset program and the initial rear zero, independently of i.
        words = [(2, 0), (1, 1), (3, 1), (0, 0), (1, 0), (2, 1)]
        bits = "".join(flow.block(d, s)[::-1] for d, s in words)
        row = Row(bits[::-1]+flow.data(2), 408-len(bits), flow.block(0, 0)[::-1])
        t, x = 0, 408
        windows = []
        for d, _ in words + [(0, 0)]:
            windows.extend((t+15*z, x+15*z, 1) for z in range(6))
            t += 14850+1140*d
            x -= 6946+547*d
        _, samples = sample(row, windows)
        self.assertEqual([samples[k:k+6].index("0") for k in range(0, len(samples), 6)],
                         [2, 3, 3, 3, 4, 5, 5])

    def test_python(self):
        y = flow.machine(2, 1)
        self.assertEqual(flow.divide(y, 2, backend="python")[1], flow.divide(y, 2)[1])

    def test_invalid(self):
        for d, i in [(0, 1), (2, -1)]:
            with self.assertRaises(ValueError):
                flow.machine(d, i)
        with self.assertRaises(ValueError):
            flow.lag_bit(2, 1, -1)


if __name__ == "__main__":
    unittest.main()
