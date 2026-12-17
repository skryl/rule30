import ast
import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import raw
from research.tag_relay_apex.bobbin_nand.tag_relay_apex_bobbin_nand import (CONTENTS, PAIRS, PERIOD, START, board, certificate,
                                       dictionary, marker, packet, replay, time)

LEAN = Path(__file__).resolve().parents[3] / "Rule30"


class BobbinNand(unittest.TestCase):
    def test_certificates(self):
        source = (LEAN / "TagRelayApexBobbinNandCheck.lean").read_text()
        for (a, b), target in zip(PAIRS, (7, 6, 14, 4)):
            i, path = certificate(a, b)
            self.assertEqual(i, target)
            match = re.search(rf"def path{packet(a, b)} : Nat := (0x[0-9a-f]+)", source)
            self.assertEqual(path, int(match.group(1), 16))

    def test_row_codes(self):
        lines = (LEAN / "TagRelayApexBobbinNandRead.lean").read_text()
        first, rest = lines.split("def opener", 1)
        later = rest.split("def ticket", 1)[0]
        tags = {int(q): (int(i), int(j)) for q, i, j in
                re.findall(r"\| (\d+) => \((\d+),(\d+)\)", first)}
        controls = {int(q): int(i) for q, i in re.findall(r"\| (\d+) => (\d+)", later)}
        self.assertEqual((tags, controls), dictionary())
        payloads = {int(i): tuple(ast.literal_eval(v)) for i, v in
                    re.findall(r"\| (\d+) => (\[.*?\])", lines)}
        self.assertEqual(CONTENTS, payloads)
        for words in CONTENTS.values():
            self.assertEqual(tuple(raw(words[0], 4)), words)
        self.assertEqual([time(n) for n in (0, 4, 5, 7, 12, 17, 22)],
                         [0, 4, 466, 468, 18020, 35572, 53124])

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_independent(self):
        reference = board(False, False, turns=1)
        for a, b in PAIRS:
            x = board(a, b, turns=1)
            self.assertEqual(x.start, reference.start)
            self.assertEqual(len(x.data), len(reference.data))
            changed = {x.start+i for i, (u, v) in enumerate(zip(x.data, reference.data)) if u != v}
            self.assertEqual(changed, {j for j, bit in ((205, a), (200, b)) if bit})
        self.assertEqual(len(marker()), 6210)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_ordinary_commands_and_no_off_schedule_alarms(self):
        for (a, b), n, label in zip(PAIRS, (12, 17, 22, None), (7, 6, 14, 4)):
            r = replay(a, b, right="1101010001")
            self.assertEqual(r.labels[0], label)
            if n is None:
                self.assertFalse(r.stamps)
                self.assertTrue(all(word for _, _, word in r.samples))
                self.assertEqual(r.labels, (4, 8, 1, 0, 4))
            else:
                self.assertEqual(len(r.samples), n+1)
                self.assertEqual(r.samples[-1], (time(n), 2, ""))
                self.assertEqual(r.stamps, tuple(range(time(n), START+4*PERIOD+1, PERIOD)))
            self.assertEqual(r.events, tuple(t+2109 for t in r.stamps))


if __name__ == "__main__":
    unittest.main()
