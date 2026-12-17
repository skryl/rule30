import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_clip.cyclic_scan_clip import FRONT, IDLE, PERIOD, bank, board, letter, replay, source, store
from research.cyclic.scan_twin.cyclic_scan_twin import as_pair
from research.forward_loom_braid.trio.forward_loom_braid_trio import station
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


BITS = ("00", "01", "10", "11")
RAW = INVERSE_EXE.is_file() and EXE.is_file()


class ClipTests(unittest.TestCase):
    def test_contact_cones(self):
        # All four data states, both generated payload assignments and
        # every unknown bit inside the 17-tick cone.
        for z, live in product(range(4), (False, True)):
            a, b = as_pair(z)
            inputs = int(station(*as_pair(store(z)), 1)[::-1], 2)
            prefix = FRONT[live] | (inputs << 26)
            for east in range(256):
                packed = prefix | east << 37
                q6 = _evolve(packed, 6)
                q8 = _evolve(q6, 2)
                q = _evolve(q8, 2)
                head = f"{q6>>23&1}{q8>>20&1}{q8>>14&1}"
                self.assertEqual(head, letter(a) if live else IDLE)
                for flip in range(1+live):
                    result = _evolve(q ^ (flip << 16), 7) & 2047
                    out = 2*b+(1^a^flip) if live else bank(False, z)
                    pins = station(*as_pair(out), 1)
                    self.assertEqual(result, int(pins[::-1], 2))

    @unittest.skipUnless(RAW, "build orbit_fast and preload_fast for long raw orbits")
    def test_ordinary(self):
        west = {board(2, bits, 6).data[:-11] for bits in BITS}
        self.assertEqual(len(west), 1)
        self.assertEqual(len(west.pop()), 6*PERIOD)
        for bits in BITS:
            _, trace = replay(2, bits, east="1110001", right="10110")
            self.assertEqual([u.seen for u in trace[4:]], [u.append for u in trace[:2]])
            self.assertEqual(trace[-1].pending, bits)
        _, plain = replay(0, "01", visits=6)
        self.assertEqual([v.append for v in plain[:4]], [v.seen for v in plain[2:]])

    @unittest.skipUnless(RAW, "build orbit_fast and preload_fast for long raw orbits")
    def test_two_generated_edits(self):
        for a, b in product((0, 1), repeat=2):
            changes = [(k, "write") for k, v in enumerate((a, b)) if v]
            _, trace = replay(2, "01", changes=changes)
            self.assertEqual([u.seen for u in trace[:4]], ["100", "010", IDLE, IDLE])
            self.assertEqual([u.append for u in trace[:2]], [letter(1-a), letter(b)])
            self.assertEqual(trace[1].committed, f"{1-a}{b}")
            self.assertEqual(trace[2].committed, f"{1-b}{a}")
            self.assertEqual(trace[3].committed, f"{1-b}{a}")
            self.assertEqual([u.seen for u in trace[4:]], [letter(1-a), letter(b)])

    @unittest.skipUnless(RAW, "build orbit_fast and preload_fast for long raw orbits")
    def test_joint_bank_after_generation(self):
        for a, b in product((0, 1), repeat=2):
            changes = [(2, pin) for pin, flip in (("low", a), ("high", b)) if flip]
            _, trace = replay(2, "01", changes=changes)
            self.assertEqual([u.append for u in trace[:4]], ["010", "100", IDLE, IDLE])
            self.assertEqual(trace[2].committed, "10")
            self.assertEqual(trace[3].committed, f"{1-b}{a}")
            self.assertEqual([u.seen for u in trace[4:]], [letter(1-a), letter(b)])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source(-1, "01")
        with self.assertRaises(ValueError):
            replay(1, "01", changes=[(2, "write")])
        with self.assertRaises(ValueError):
            replay(1, "01", changes=[(1, "low")]*2)
        with self.assertRaises(ValueError):
            replay(1, "02")


if __name__ == "__main__":
    unittest.main()
