import random
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_clash.double_relay_bobbin_track_post_clash import STATION, clashes, drifts, reconstruct, replay
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class ClashTests(unittest.TestCase):
    def test_phases(self):
        found = tuple(clashes())
        self.assertEqual((len(found), found[0]), (3963, 1))
        self.assertEqual(max(b-a-1 for a, b in
                            zip(found, found[1:]+(STATION+1,))), 3005)
        self.assertFalse(drifts("0101"))
        self.assertTrue(drifts("0111"))

    def test_walks(self):
        rng = random.Random(157)
        for _ in range(100):
            x = Row("".join(rng.choices("01", k=130)), -80, "110", "01011")
            path = [rng.randrange(-18, 18)]
            for _ in range(90):
                path.append(path[-1]+rng.choice((-1, -1, -1, 0, 0, 1, 2, 5)))
            _, pairs = sample(x, ((i, j, 2) for i, j in enumerate(path)), "python")
            low, bits = reconstruct(path, pairs)
            self.assertEqual(low, path[-1]-90)
            self.assertEqual(bits, "".join(str(x[i]) for i in range(low, path[0]+2)))

    def test_boundaries(self):
        self.assertEqual(reconstruct([2], ["10"]), (2, "10"))
        self.assertEqual(reconstruct([0, 8], ["11", "01"]), (7, ""))
        with self.assertRaises(ValueError):
            reconstruct([1, -1], ["00", "11"])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_raw(self):
        results = list(replay())
        self.assertEqual([bits for _, bits in results], ["0101"]*2+["0111"]*4)


if __name__ == "__main__":
    unittest.main()
