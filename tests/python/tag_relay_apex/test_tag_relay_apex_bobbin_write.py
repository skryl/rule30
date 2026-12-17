import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import pop, scan
from research.tag_relay_apex.bobbin.tag_relay_apex_bobbin import certificate, controls
from research.tag_relay_apex.bobbin_write.tag_relay_apex_bobbin_write import DOMAIN, LABEL, MESSAGES, SEEDS, parse, replay


class BobbinWrite(unittest.TestCase):
    def test_closure(self):
        self.assertEqual(len(LABEL), 15)
        self.assertEqual({s.ones[0] for s in DOMAIN.values() if s.ones}, set(range(5)))
        self.assertEqual([LABEL[scan(0, seed)] for seed in SEEDS], [3, 15])
        table = controls()[2]
        for i, s in DOMAIN.items():
            self.assertEqual(parse(MESSAGES[i]), s)
            self.assertEqual(DOMAIN[table[i]], pop(s) if s.ones else s)
        for i, j in ((1, 11), (11, 1), (15, 2), (2, 15)):
            self.assertEqual(parse(MESSAGES[i] ^ 1), DOMAIN[j])

    def test_sender_certificates(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "TagRelayApexBobbinWriteCheck.lean"
        source = path.read_text()
        face, edges, table, _ = controls()
        for i, j, label in ((3, 7, 3), (15, 0, 2)):
            edited = MESSAGES[i] ^ (1 << j)
            self.assertEqual(parse(edited), DOMAIN[label])
            trace, target, route = certificate(face, edited)
            self.assertEqual(trace, edges)
            self.assertEqual(target, table[18-i])
            digits = re.search(rf"def path{i} : Nat := (0x[0-9a-f]+)", source)
            self.assertEqual(route, int(digits.group(1), 16))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_source_and_repair(self):
        sent = replay(SEEDS[0], first=True, right="1001")
        repair = replay(SEEDS[0], first=True, second=True, right="1001")
        self.assertEqual(sent.labels, (3, 1, 0, 4, 8, 1))
        self.assertEqual(repair.labels, (3, 1, 14, 6, 7, 5))
        self.assertEqual(sent.before[0], sent.after[0])
        self.assertEqual(sent.flags[0][0], 1)
        self.assertEqual(sent.flags[1][1], 1)
        self.assertEqual(repair.after[1], DOMAIN[11])
        self.assertEqual((sent.flags[2][2], repair.flags[2][2]), (0, 1))
        self.assertEqual((sent.hits, repair.hits), ((), (89869,)))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_third_slot(self):
        a = replay(SEEDS[1], first=True)
        self.assertEqual(a.before[0], DOMAIN[15])
        self.assertEqual(a.after[0], DOMAIN[2])
        self.assertEqual(a.labels, (15, 11, 14, 6, 7, 5))
        self.assertEqual(a.hits, (89869,))


if __name__ == "__main__":
    unittest.main()
