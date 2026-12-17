"""Measure complete pulse schedules and compare every column bit."""
import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.beacon.double_relay_beacon import PERIOD, code, cycle, install, replay
from research.double_relay.port_alternate.double_relay_port_alternate import cycle as ordinary, source
from research.general.orbits.orbits import EXE


class Tables(unittest.TestCase):
    def test_conjugacy(self):
        for w, v in (("00", "1"), ("010", "101"), ("100", "01")):
            terms = cycle(w, v)
            start = ordinary(w, v)
            self.assertEqual(len(terms), len(w)+len(v)+2)
            for i, q in product(range(len(terms)), range(5)):
                y = code(w, v, i, q)
                self.assertEqual(code(w, v, i, y), q)
                self.assertEqual(terms[i][y], code(w, v, (i+1) % len(terms), start[i][q]))

    def test_reject(self):
        for w, v in (("", "1"), ("1", "1"), ("100", "10")):
            with self.assertRaises(ValueError):
                cycle(w, v)
        with self.assertRaises(ValueError):
            replay("0", "1", 2, edit=2)
        with self.assertRaises(ValueError):
            replay("0", "1", 0)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_ordinary(self):
        for w, v, rounds in (("00", "1", 3), ("010", "101", 2)):
            p = len(w)+len(v)+2
            a, b = (install(w, v, rounds, bit).row for bit in (0, 1))
            self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
            self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, b.data, strict=True))
                              if x != y], [-2])
            pair = [replay(w, v, rounds, bit) for bit in (0, 1)]
            for bit, obs in enumerate(pair):
                model = source(w, v).states(str(bit)+"1", p*rounds-1)
                self.assertEqual(obs.heads, "".join(q[0] for _, q in model))
                self.assertEqual(obs.written, obs.received)
                indices = [p*k+(p-1 if bit ^ (k % 2) else len(v)+1) for k in range(rounds)]
                self.assertEqual(obs.events, [i*PERIOD+6034 for i in indices])
                self.assertEqual([i for i, q in enumerate(obs.station) if q == 0], indices)
            actual = [t for t, (x, y) in enumerate(zip(pair[0].bits, pair[1].bits, strict=True))
                      if x != y]
            self.assertEqual(actual, [(p*k+j)*PERIOD+1253 for k in range(rounds)
                                      for j in (len(v)+1, p-1)])

    def test_regenerated(self):
        base = replay("00", "1", 3)
        edited = replay("00", "1", 3, edit=1)
        self.assertEqual((base.written, base.received), ("101", "101"))
        self.assertEqual((edited.written, edited.received), ("100", "110"))
        self.assertEqual(base.events, [32298, 51996, 97958])
        self.assertEqual(edited.events, [32298, 65128, 84826])
        self.assertEqual(edited.heads, "11001"+"11001"+"01100")
        actual = [t for t, (x, y) in enumerate(zip(base.bits, edited.bits, strict=True)) if x != y]
        self.assertEqual(actual, [PERIOD*i+1253 for i in (7, 9, 12, 14)])
        self.assertEqual(replay("00", "1", 2, 1, edit=0).bits, replay("00", "1", 2, 0).bits)


if __name__ == "__main__":
    unittest.main()
