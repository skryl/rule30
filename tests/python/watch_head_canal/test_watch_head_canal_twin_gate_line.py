import unittest
from itertools import product

from research.watch_head_canal.twin_gate_line.watch_head_canal_twin_gate_line import PAIRS, PROBES, board, distance, replay


class CanalTwinLineTests(unittest.TestCase):
    def test_common_patch(self):
        d = distance(0)
        x = board("00")
        self.assertEqual((x.start, len(x.data)), (d-163, 704))
        for uv, delta in (("10", [25, 35]), ("01", [31]), ("11", [25, 31, 35])):
            changes = [x.start+i-d for i, (a, b) in enumerate(zip(x.data, board(uv).data)) if a != b]
            self.assertEqual(changes, delta)

    def test_ordinary(self):
        for uv, local, bits, alarm in (("00", 71, "1111", 1763), ("10", 84, "1101", 1776),
                                       ("01", None, "0000", None), ("11", 71, "1111", 1763)):
            r = replay(uv)
            self.assertEqual((r.local, r.probes, r.alarm), (local, bits, alarm))
            self.assertEqual(r.flips, ())
            self.assertEqual(r.tapes[-1] == "", alarm is not None)
            self.assertEqual(r.fire, alarm-8 if alarm else None)

    def test_four_opposite_edits(self):
        for uv, name in product(PAIRS, PROBES):
            natural = replay(uv)
            r = replay(uv, flip=name, right="001101")
            tick, site, packet = PROBES[name]
            self.assertEqual(r.flips, ((tick, distance(0)+site),))
            self.assertGreater(tick, 84)
            self.assertEqual((r.local, r.tapes), (natural.local, natural.tapes))
            self.assertEqual(r.packet, packet if uv == "01" else None)
            self.assertEqual(r.alarm, packet+1298 if uv == "01" else None)

    def test_same_column(self):
        for n in (0, 1, 3):
            low = replay("01", n=n, flip="early")
            high = replay("01", n=n, flip="late")
            self.assertEqual(low.flips[0][1], high.flips[0][1])
            self.assertEqual(high.flips[0][0]-low.flips[0][0], 13)
            self.assertEqual(low.alarm, 1763+1677*n)
            self.assertEqual(high.alarm, 1776+1677*n)
            self.assertEqual(low.alarm, replay("11", n=n).alarm)
            self.assertEqual(high.alarm, replay("10", n=n).alarm)

    def test_scalar(self):
        for uv, edit in (("10", None), ("01", "west"), ("00", "gate")):
            a = replay(uv, flip=edit)
            b = replay(uv, flip=edit, backend="python")
            self.assertEqual((a.local, a.probes, a.packet, a.fire, a.alarm),
                             (b.local, b.probes, b.packet, b.fire, b.alarm))


if __name__ == "__main__":
    unittest.main()
