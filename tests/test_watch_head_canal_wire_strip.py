import unittest

from research.watch_head_canal.wire.watch_head_canal_wire_strip import WORDS, commands, replay, upper


class WireStripTests(unittest.TestCase):
    def test_single_literal_pins(self):
        for word in WORDS:
            for i, site in enumerate((37, 33, 27)):
                other = word[:i]+str(1-int(word[i]))+word[i+1:]
                self.assertEqual(upper(word) ^ upper(other), 1 << site)

    def test_physical_head(self):
        for word in WORDS:
            records = commands(word)
            self.assertEqual(len(records), 2+int(word[1]))
            self.assertEqual([v[2] for v in records[:2]], [33, 27])
            self.assertEqual([v[3] for v in records[:2]], list(map(int, word[1:])))
            if word[1] == "1":
                tick = {"010": 2248, "011": 2120, "110": 3272, "111": 3144}[word]
                self.assertEqual(records[-1], (tick, word[0], 17+2*int(word[2]), int(word[0])))

    def test_all_eight(self):
        outcomes = [replay(w)[3] for w in WORDS]
        self.assertEqual(outcomes, [None]*6+[1912038, 1912025])

    def test_raw_diagnostic(self):
        # On a zero first bit the read-time intervention is not a valid
        # exchange between programs. 001 and 101 are false positives.
        self.assertEqual([replay(w, "raw")[3] for w in WORDS],
                         [None, 1912350, 1912038, 1912025, None, 1912246, None, None])

    def test_veto_and_swap(self):
        for b, expected in enumerate((1912025, 1912038)):
            word = "11"+str(b)
            self.assertIsNone(replay(word, "mark")[-1])
            self.assertIsNone(replay(word, "birth")[-1])
            self.assertEqual(replay(word, "second", n=5)[-1], expected+645)
            samples, k, d, report = replay(word, "twice")
            self.assertEqual((samples, k, d, report), ((b, 1-b), 1, 239+13*b, None))
