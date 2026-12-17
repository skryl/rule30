import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.penta_toll_swift.wake.penta_toll_swift_wake import (
    ADDRESSES, PERIOD, circuit, closed, compact, controls, header, packet, replay,
    transmitter, western, windows,
)


class WakeGateTests(unittest.TestCase):
    def test_two_input_truth_tables(self):
        for q, b in product(range(2), repeat=2):
            with self.subTest(q=q, b=b):
                result = circuit(q, b, backend="python")
                self.assertEqual((result.nand, result.xor), (1 - q*b, q ^ b))
                self.assertEqual(result.returned, (result.nand, result.xor))
                self.assertEqual(result.guard, 1-q)
                self.assertEqual(result.nor, 1-(q | b))
                rays, gates = controls(q, b)
                self.assertEqual(rays, ADDRESSES)
                self.assertEqual([(g.source, g.target) for g in gates], list(zip(rays, rays[1:])))
                self.assertEqual(gates[-1].control_site, 4)
                self.assertFalse(gates[-1].inverted)

    def test_remove_one_mark(self):
        # The two early outputs agree. Removing either mark can make the
        # subsequent zero test fail on a fresh, unmodified orbit.
        for q, b, site in ((0, 0, 16), (1, 1, 12)):
            with self.subTest(q=q, b=b, site=site):
                data = packet(q, b)
                self.assertEqual(data[site], "1")
                other = Row(data[:site] + "0" + data[site+1:])
                points = [(1, 5, 1), (2, 5, 1), (249, 252, 1)]
                first = sample(Row(data), points, "python")[1]
                second = sample(other, points, "python")[1]
                self.assertEqual(first[:2], second[:2])
                self.assertNotEqual(first[2], second[2])

    def test_all_compact_payloads(self):
        for n in range(6):
            words = {"".join(v) for v in product("01", repeat=n)}
            actual = set()
            for w in words:
                train = compact(1, 0, w, hops=2)
                self.assertEqual(train.payloads, (train.payloads[0],) * 3)
                actual.add(train.payloads[0])
            self.assertEqual(words, actual)

    def test_compact_against_full_cone(self):
        word = "1011"
        for q, b in product(range(2), repeat=2):
            train = compact(q, b, word)
            row = Row(word[::-1] + header(q, b), -len(word))
            points = [(m*train.delay+j, position, 1)
                      for m, position in enumerate(train.positions) for j in range(1, 10)]
            observed = "".join(sample(row, points, "python")[1])
            self.assertEqual(observed, "".join(a+b for a, b in zip(train.headers, train.payloads)))

    def test_invalid(self):
        for task in (lambda: packet(2, 0), lambda: controls(0, 1, 1),
                     lambda: replay(0, 0, 0), lambda: compact(0, 0, "2"),
                     lambda: closed(1, 0, 3, 2), lambda: windows(1, 0, 0)):
            with self.assertRaises(ValueError):
                task()


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class WakeReceiverTests(unittest.TestCase):
    def test_clock_and_feedback(self):
        for q, b in product(range(2), repeat=2):
            with self.subTest(q=q, b=b):
                trial = replay(q, b, 3)
                self.assertEqual(trial.gates, circuit(q, b))
                self.assertEqual(trial.raw_register, str(q) + ("010" if q*b else "101"))
                self.assertEqual(trial.starts, (0, PERIOD, 2*PERIOD))
                self.assertEqual(trial.alarms, () if q*b else trial.starts)
                self.assertEqual(trial.moving[1][0:3], f"{1-q}{1-q*b}{1-(q|b)}")

    def test_consistent_west_and_deeper_digits(self):
        self.assertTrue(western(2, "auto").endswith(western(1, "auto")))
        rays, gates = controls(0, 0, 14)
        self.assertEqual(rays[8:], (1, -2, -3, -5, -14, -15))
        self.assertEqual(len(gates), 13)

    def test_returned_operands_and_alarm(self):
        expected = {(0, 0): 11235, (0, 1): 150309, (1, 0): 150309, (1, 1): 80772}
        for (q, b), t in expected.items():
            tri = closed(q, b, 3)
            self.assertEqual(tri.reports, (t,))
            self.assertEqual(tri.values, tuple((q+b+i) % 3 for i in range(4)))
            self.assertEqual(tri.pairs[1:], tuple(s[::-1] for s in tri.sends))
        self.assertEqual(closed(1, 1, 4, 4).values, (3, 0, 1, 2, 3))

    def test_incremented_word(self):
        result = transmitter("110")
        self.assertEqual(result.emitted, "001")
        self.assertEqual(result.returned, result.emitted)
        self.assertEqual(result.inverted, "110")
        self.assertEqual(result.input_carry, "111")
        self.assertEqual(result.next_carry, "110")
        self.assertEqual(result.lag_exponent, 2*PERIOD*3+7)

    def test_physical_control(self):
        down = windows(0, 0, 8)
        up = windows(0, 1, 8)
        self.assertEqual(down.pairs, (1, 0, 3, 2)*2)
        self.assertEqual(up.pairs, (3, 0, 1, 2)*2)
        self.assertEqual(down.pairs[1], up.pairs[1])
        self.assertNotEqual(down.adjacent[1], up.adjacent[1])
        self.assertEqual(down.stream_lengths[:4], (192, 448, 704, 960))
