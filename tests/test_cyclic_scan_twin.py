import unittest
from itertools import product

from research.cyclic.scan_twin.cyclic_scan_twin import SPIN, board, direct, replay


BITS = ("00", "01", "10", "11")


class TwinTests(unittest.TestCase):
    def test_all_maps(self):
        maps = tuple("".join(t) for t in product("0123", repeat=4))
        for i in range(0, 256, 16):
            # Independent station edits force each input on each actual map.
            fs = maps[i:i+16]
            for z in range(4):
                edits = []
                expected = z
                for k, f in enumerate(fs):
                    for bit, name in ((2, "a"), (1, "b")):
                        if (expected ^ z) & bit:
                            edits.append((k, name))
                    expected = int(f[z])
                result = replay(BITS[z], fs, right="10110", flips=edits)
                self.assertEqual([s.pair for s in result.stations[1:]],
                                 [BITS[int(f[z])] for f in fs])

    def test_shared_control(self):
        fs = [SPIN, "0213", "3332", "1110"]
        west = {board(z, fs, backend="python").data[:-11] for z in BITS}
        self.assertEqual(len(west), 1)
        self.assertEqual(len(west.pop()), 232*len(fs))
        for z in BITS:
            x = replay(z, fs, right="1", backend="python")
            self.assertEqual(x.stations, replay(z, fs, east="101100", right="010").stations)
            self.assertEqual(x.stations[-1].site, -75*len(fs))

    def test_recurrent(self):
        fs = [SPIN]*9
        normal = replay("01", fs)
        self.assertEqual([u.pair for u in normal.stations], ["01", "10", "11"]*3 + ["01"])
        for j, pin in product(range(5), ("a", "b")):
            changed = replay("01", fs, flips=[(j, pin)])
            self.assertEqual(changed.stations[:j+1], normal.stations[:j+1])
            for i in range(j+1, 10):
                self.assertNotEqual(changed.stations[i], normal.stations[i])

    def test_direct(self):
        for z, mode, pin, s in product(BITS, range(8), range(2), range(2)):
            if not pin and mode not in (2, 6, 7):
                continue
            a, b = map(int, z)
            w = direct(z, mode, pin=pin, incoming=s, east="1100101", right="10111", backend="python")
            if mode == 2:
                self.assertEqual(w, str(a ^ b)+str(b & pin))
            elif mode == 3:
                self.assertEqual(w, BITS[(int(z, 2)+1) % 4])
            elif mode == 5:
                self.assertEqual(w, BITS[(int(z, 2)-1) % 4])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("12", [])
        with self.assertRaises(ValueError):
            replay("00", ["0124"])
        with self.assertRaises(ValueError):
            replay("00", [SPIN], flips=[(1, "a")])
        with self.assertRaises(ValueError):
            direct("11", 1, pin=0)


if __name__ == "__main__":
    unittest.main()
