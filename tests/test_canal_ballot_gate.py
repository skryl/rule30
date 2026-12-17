import unittest
from itertools import product

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM, encode, reference, replay, when
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


CASES = tuple("".join(pair) for pair in product("01", repeat=2))


class BallotGate(unittest.TestCase):
    def test_field(self):
        for bits in CASES:
            x = encode(bits, 2)
            self.assertEqual((x[1118], x[1120]), (1-int(bits[0]), int(bits[1])))
            for j in range(-534, 2200):
                if j not in (1118, 1120):
                    self.assertEqual(x[j], COLUMNS[-j % 533] >> 11 & 1)

    def test_ordinary(self):
        for bits in CASES:
            trace = replay(bits, steps=80, backend="python")
            source = tuple(w for _, w in PROGRAM.states(bits+"1", 80))
            self.assertEqual(tuple(w for _, w in trace.commands), source)
            self.assertEqual(trace.probes, ((bits == "11"),)*2)
            self.assertEqual(trace.alarm, 229 if bits == "11" else None)
            self.assertEqual(trace.contact, 221 if bits == "11" else None)
            if bits == "11":
                self.assertEqual(trace.commands[-4:], ((63, "01"), (86, "1"),
                                                        (228, "0"), (229, "")))

    def test_independent_switches(self):
        for bits, changes in product(CASES, repeat=2):
            with self.subTest(bits=bits, changes=changes):
                trace = replay(bits, 1, changes, backend="python")
                left = int(bits == "11")
                right = left ^ int(changes[0])
                outcome = right ^ int(changes[1])
                self.assertEqual(trace.probes, (left, right))
                self.assertEqual(trace.relays, (("1" if outcome else "01"),)*14)
                self.assertEqual(trace.alarm, 1906 if outcome else None)
                self.assertEqual(trace.contact, 1898 if outcome else None)
                self.assertEqual(tuple(w for _, w in trace.commands)[:8],
                                 tuple(reference(bits, steps=7)))
                self.assertEqual(trace.commands[8][1], "01" if right else "1")

    def test_longer_route(self):
        trace = replay("11", 5)
        self.assertEqual(len(trace.relays), 66)
        self.assertEqual(trace.alarm, 8614)
        self.assertTrue(all(when(k, 5) < when(k+1, 5) for k in range(300)))
        self.assertEqual(replay("00", 3, "11").alarm, None)

    def test_invalid(self):
        for bits in ("", "0", "1x", "001"):
            with self.assertRaises(ValueError):
                encode(bits)
        with self.assertRaises(ValueError):
            replay("01", -1)
        with self.assertRaises(ValueError):
            replay("01", switches="111")
        with self.assertRaises(ValueError):
            replay("01", steps=10)


if __name__ == "__main__":
    unittest.main()
