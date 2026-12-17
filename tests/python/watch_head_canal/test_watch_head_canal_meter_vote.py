import unittest

from research.watch_head_canal.meter_vote.watch_head_canal_meter_vote import DATA, WORDS, edge, install, replay


class VoteTests(unittest.TestCase):
    def test_only_three_pins(self):
        blank = install("000")
        for bits in WORDS:
            row = install(bits)
            self.assertEqual("".join(str(row[i]) for i in DATA), bits)
            self.assertTrue(all(row[i] == blank[i] for i in range(1, 64) if i not in DATA))
            self.assertEqual((row.left, row.right), (blank.left, blank.right))

    def test_every_word_and_veto(self):
        for bits in WORDS:
            with self.subTest(bits=bits):
                result = replay(bits)
                self.assertEqual(result.commands[:4], (
                    (0, "1", "11"), (19, "11", ""), (26, "1", "11"), (45, "11", "")))
                if bits.count("1") >= 2:
                    self.assertEqual(result.commands[4:], (
                        (52, "1", "10"), (71, "10", ""), (78, "0", ""), (97, "", "")))
                    self.assertEqual((result.empty, result.alarm), (97, 125))
                    result = replay(bits, veto=True)
                self.assertEqual((result.empty, result.alarm), (None, None))
                self.assertTrue(all(w in ("1", "11") for _, w, _ in result.commands))

    def test_disturb_every_tick(self):
        for bits in WORDS:
            with self.subTest(bits=bits):
                expected = replay(bits)
                edits = [(t, edge(t, expected.alarm is not None)+d)
                         for t in range(expected.alarm or 312) for d in (1, 2, 4)]
                for backend in ("python", "auto"):
                    r = replay(bits, edits=edits, backend=backend, tail="1011100")
                    self.assertEqual(r.commands, expected.commands)
                    self.assertEqual(r.alarm, expected.alarm)

    def test_rejected_edits(self):
        with self.assertRaises(ValueError):
            install("11")
        with self.assertRaises(ValueError):
            replay("001", veto=True)
        for bits, t, j in (("111", 1, 62), ("011", 53, 6), ("101", 72, -2), ("010", 72, 11)):
            with self.assertRaises(ValueError):
                replay(bits, edits=[(t, j)])


if __name__ == "__main__":
    unittest.main()
