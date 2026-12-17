import unittest

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_shuttle.cyclic_scan_shuttle import (FINAL, PERIOD, PHASE, PROGRAM, RISE, SIGNAL, TAG,
                                  board, replay, source, three, update)
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import words
from research.two_feedback.five.two_feedback_five import PACKETS


BITS = ("00", "01", "10", "11")
RAW = INVERSE_EXE.is_file() and EXE.is_file()


class ShuttleTests(unittest.TestCase):
    def test_real_tag_steps(self):
        for mask in words(5):
            for initial in BITS:
                original = data = source(mask, initial)
                z = int(initial, 2)
                for _ in range(2):
                    for i in range(len(mask)+2):
                        z = update(mask, i)[z]
                        head = "".join(str(PACKETS[TAG[z]] >> j & 1) for j in (4, 1, 2))
                        self.assertEqual(head, data[:3])
                        tail = data[3:]
                        for app in PROGRAM:
                            data = data[1:]+(app if data[0] == "1" else "")
                        self.assertEqual(data, tail+SIGNAL[z][:3])
                self.assertEqual(data, original)
                self.assertEqual(z, int(initial, 2))

    def test_variable_east(self):
        # Exactly enough suffix bits to cover each output cone.
        for z, signal in enumerate(SIGNAL):
            bits = FINAL | PACKETS[TAG[z]] << 22
            mask = (1 << len(signal))-1
            value = int(signal[::-1], 2)
            for suffix in range(1 << (len(signal)+2)):
                self.assertEqual(_evolve(bits | suffix << 30, 16) & mask, value)
            changes = (0, 1, 5) if z % 2 == 0 else (0,)
            for flip in changes:
                goal = packet(PHASE[z ^ (2 if flip else 0)])
                bits = RISE[2] | (value ^ flip) << 30
                mask2 = (1 << len(goal))-1
                for suffix in range(1 << (6+len(goal)-len(signal))):
                    result = _evolve(bits | suffix << (30+len(signal)), 18)
                    self.assertEqual(result & mask2, int(goal[::-1], 2))

    @unittest.skipUnless(RAW, "build orbit_fast and preload_fast for long raw orbits")
    def test_passes(self):
        mask = "10"
        west = {board(mask, z, 8).data[:-11] for z in BITS}
        self.assertEqual(len(west), 1)
        self.assertEqual(len(west.pop()), PERIOD*8)
        for z in BITS:
            _, v = replay(mask, z, east="011001", right="10011")
            self.assertEqual(v[-1].returned, z)
            self.assertEqual([u.seen for u in v[4:]], [u.sent for u in v[:4]])

    @unittest.skipUnless(RAW, "build orbit_fast and preload_fast for long raw orbits")
    def test_generated_edit(self):
        for z in BITS[:2]:
            _, ref = replay("11", z, visits=5)
            _, single = replay("11", z, visits=5, edit="cell")
            _, both = replay("11", z, visits=5, edit="block")
            self.assertEqual(single, both)
            self.assertNotEqual(ref[0].delay, single[0].delay)
            self.assertEqual([(u.seen, u.sent) for u in ref[:4]],
                             [(u.seen, u.sent) for u in single[:4]])
            self.assertEqual(single[4].seen, ref[0].seen)
            self.assertEqual(ref[4].seen, ref[0].sent)
            self.assertNotEqual(single[4].seen, ref[4].seen)

    @unittest.skipUnless(RAW, "build orbit_fast and preload_fast for long raw orbits")
    def test_three(self):
        self.assertEqual([three(z, right="10110")[1:] for z in BITS],
                         [("011", "00"), ("110", "01"), ("000", "11"), ("000", "11")])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("2")
        with self.assertRaises(ValueError):
            replay("", "10", edit="cell")
        with self.assertRaises(ValueError):
            replay("01", visits=0)
        with self.assertRaises(ValueError):
            update("", 2)


if __name__ == "__main__":
    unittest.main()
