import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.triple.tag_relay_apex_triple import PERIOD, WORDS, controls, replay, step


class ApexTriple(unittest.TestCase):
    def test_domains(self):
        for k, current in enumerate(WORDS):
            words = [w for w in current if w is not None]
            self.assertEqual(len(words), 14 - 2*k)
            self.assertEqual(len(set(words)), len(words))
            self.assertEqual(current[5], "")
            self.assertTrue(all(step(w, k) in WORDS[(k+1) % 3] for w in words))
            face, trace = controls(k)
            self.assertEqual((len(face), len(trace)), (369, 260))
        with self.assertRaises(ValueError):
            replay("00")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_all_triples(self):
        empty = {"000": 3, "100": 4, "010": 5, "111": 11}
        for i in range(8):
            initial = f"{i:03b}"
            _, ticks, path = replay(initial, 12, "110010", left="10010", right="1011")
            self.assertEqual(ticks, 12*PERIOD)
            self.assertEqual(path.index("") if "" in path else None, empty.get(initial))
            self.assertEqual(path[0], initial)
        self.assertEqual(path[3], "0101")


if __name__ == "__main__":
    unittest.main()
