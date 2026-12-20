import subprocess
import unittest

from research.general.channel.channel import observe
from research.general.orbits.orbits import EXE, rays
from research.general.rule30.rule30 import Row


class RayTest(unittest.TestCase):
    def test_all_matches(self):
        row = Row("1101010", -51, "10001", "1001011")
        site = -65
        backends = ("python", "auto", "scalar") if EXE.is_file() else ("python",)
        for stop, size in [(0, 1), (0, 64), (31, 13), (64, 63), (173, 64), (251, 3)]:
            edits = [(0, site-1), (4, 999), (0, site), (5, site+12), (5, site+12),
                     (stop, site+stop)]
            windows = [(t, site+t, size) for t in range(stop+1)]
            raw = list(observe(row, windows, flips=edits))
            for word in {raw[0], raw[-1], "0"*size}:
                expected = [t for t, value in enumerate(raw) if value == word]
                for name in backends:
                    self.assertEqual(rays(row, word, stop, name, site=site, flips=edits)[1],
                                     expected, (stop, size, name))

    def test_endpoint_and_edit(self):
        for name in ("python", "auto"):
            self.assertEqual(rays(Row("0"), "1", 8, name, flip=(3, 3))[1], list(range(4, 9)))
            self.assertEqual(rays(Row("0"), "0", 8, name)[1], list(range(9)))
            self.assertEqual(rays(Row("0"), "1", 0, name)[1], [])
            self.assertEqual(rays(Row("0"), "1", 8, name, flip=(0, -1))[1], [])

    def test_invalid(self):
        for word, stop in [("", 1), ("1"*65, 0), ("0", -1), ("x", 5)]:
            with self.assertRaises(ValueError):
                rays(Row("0"), word, stop)
        with self.assertRaises(ValueError):
            rays(Row("0"), "0", 5, flip=(-1, 0))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to test the raw CLI")
    def test_native_interface(self):
        r = subprocess.run([EXE, "scalar", "--rays", "1", "--flip", "1", "0"],
                           input="0"*9+"\n", text=True, capture_output=True, check=True)
        self.assertEqual(r.stdout.splitlines(), ["scalar", "2", "3", "4"])
        for word, text in [("", "0"), ("2", "0"), ("00", "0"), ("0", "00"),
                           ("1"*65, "0"*65)]:
            r = subprocess.run([EXE, "auto", "--rays", word], input=text+"\n",
                               text=True, capture_output=True)
            self.assertNotEqual(r.returncode, 0)


if __name__ == "__main__":
    unittest.main()
