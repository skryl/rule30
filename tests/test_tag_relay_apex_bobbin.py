import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import pop, raw, scan
from research.tag_relay_apex.bobbin.tag_relay_apex_bobbin import (LABELS, MESSAGE, PERIOD, STATES, board, certificate,
                                  controls, decode, replay)
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES


class Bobbin(unittest.TestCase):
    def test_all_fifo_codes(self):
        self.assertEqual(MESSAGE, (17132, 179))
        self.assertEqual(PERIOD, 17552)
        self.assertEqual(len(LABELS), 10)
        table = controls()[2]
        for i, s in STATES.items():
            q = MESSAGES[i]
            self.assertEqual(decode(q), s)
            self.assertEqual(STATES[table[i]], pop(s) if s.ones else s)
            if s.ones:
                self.assertEqual(q & 1, s.ones[1:] == (2,))
                self.assertEqual(q >> 22 & 1, s.ones[0] == 3)
            if i in (1, 11):
                self.assertEqual(decode(q ^ 1), STATES[12-i])
        self.assertEqual([LABELS[scan(0, w)] for w in (Y+Y, Y+X, X+X, X+Y)], [1, 0, 4, 8])
        self.assertEqual(scan(0, "0"*25+"00001"+"0"*10), STATES[3])

    def test_all_eighteen_certificates(self):
        directory = Path(__file__).resolve().parents[1] / "Rule30"
        face, edges, table, paths = controls()
        self.assertEqual(table, (4, 0, 11, 11, 8, 5, 7, 5, 1, 6, 9, 14, 6, 0, 6, 1))
        self.assertEqual(len(face), 369)
        data = {"patch": int(face[::-1], 2), "edges": sum(v << (2*t) for t, v in enumerate(edges))}
        data.update({f"path{i}": p for i, p in enumerate(paths)})
        extra = {}
        for i in (1, 11):
            history, landed, path = certificate(face, MESSAGES[i] ^ 1)
            self.assertEqual(history, edges)
            self.assertEqual(landed, table[12-i])
            extra[f"path{i}"] = path
        for suffix, items in (("Land", data), ("Check", extra)):
            source = (directory / f"TagRelayApexBobbin{suffix}.lean").read_text()
            for name, result in items.items():
                digits = re.search(r"def " + name + r" : Nat := (0x[0-9a-f]+)", source)
                self.assertEqual(result, int(digits.group(1), 16), name)

    def test_domain(self):
        with self.assertRaises(ValueError):
            board("11111", 1)
        with self.assertRaises(ValueError):
            replay("00001", 3, flip=3)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_generated_tail_and_counterfactual(self):
        a = replay("00001", 6, right="1011100")
        b = replay("00001", 6, flip=1, right="1011100")
        self.assertEqual(a.labels, (3, 11, 14, 6, 7, 5))
        self.assertEqual(a.dates, (0, 5, 8, 9, 12, 19))
        self.assertEqual([raw("00001", 22)[j] for j in a.dates],
                         ["00001", "00110", "1001000", "0010000", "000000100", "000"])
        self.assertEqual(a.hits, (89869,))
        self.assertEqual(b.labels, (3, 11, 0, 4, 8, 1))
        self.assertEqual(b.hits, ())
        self.assertEqual(a.before[:2], b.before[:2])
        self.assertEqual((a.after[1].ones, b.after[1].ones), ((2, 3), (2, 2)))
        self.assertEqual((a.tests[2][1], b.tests[2][1]), (1, 0))
        self.assertEqual((a.before[3], b.before[3]), (STATES[6], STATES[4]))
        boundary = 2*PERIOD+423
        self.assertEqual(a.column[:boundary], b.column[:boundary])

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_indefinite_ring_then_reverse_edit(self):
        a = replay(Y+Y, 9, flip=4, right="001010")
        self.assertEqual(a.labels, (1, 0, 4, 8, 1, 14, 6, 7, 5))
        self.assertEqual((a.before[4].ones, a.after[4].ones), ((2, 2), (2, 3)))
        self.assertEqual(a.tests[5][1], 1)
        self.assertEqual(a.hits, (8*PERIOD+2109,))


if __name__ == "__main__":
    unittest.main()
