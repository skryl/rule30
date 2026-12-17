import unittest

from research.compass_bell_seven_sound.spool.compass_bell_aperture_seven_sound_spool import read_input, replay, seed
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import PACKET


PROGRAM = Program(("10", "10", "", "10"))


class SpoolTests(unittest.TestCase):
    def compare(self, result):
        observed = [(d.phase, d.tape) for d in result.samples]
        self.assertEqual(observed, list(PROGRAM.states(result.word, len(observed) - 1)))
        for sample in result.samples:
            self.assertEqual(sample.head, int(sample.tape[0]) if sample.tape else None)
            self.assertEqual(sample.printed, PROGRAM.rules[sample.phase] if sample.head else "")

    def test_only_one_site_differs(self):
        for r in (1, 2, 7, 30):
            w = "1010" * r
            plain, live = seed(w), seed(w + "0")
            self.assertEqual(plain ^ live, 1 << (533*r+7))
            self.assertEqual(plain >> (533*r+7) & 1, 0)
            self.assertEqual(plain >> (2132*r+83), PACKET)

    def test_halting_after_generated_reads(self):
        for r in (0, 1, 2, 4):
            a = replay("1010" * r)
            self.compare(a)
            self.assertEqual(len(a.samples), 8*r + 1)
            self.assertEqual(a.samples[-1].time, 235 + 3354*r)
            self.assertEqual(a.samples[-1].site, 1066*r)
            self.assertEqual(a.alarm, 259 + 6708*r)
            printed = "".join(s.printed for s in a.samples[:4*r])
            self.assertEqual(a.samples[4*r].tape, printed)
            self.assertEqual(printed, "10" * r)
            self.assertEqual(sum(bool(s.printed) for s in a.samples), 2*r)

    def test_live_pair_regeneration(self):
        for r in (1, 2, 3):
            a = replay("1010" * r + "0")
            self.compare(a)
            printed = "".join(s.printed for s in a.samples[:4*r])
            self.assertEqual(a.samples[4*r].tape, "0" + printed)
            self.assertEqual(a.samples[4*r+1].tape, printed)
            self.assertIsNone(a.alarm)
            self.assertGreater(len(a.samples), 400)
            for j, s in enumerate(a.samples[4*r::4]):
                self.assertEqual((s.site, s.time), (533*r, 235 + 1677*r + 26*j))

    def test_flip_on_first_generated_head(self):
        r = 3
        w = "1010" * r
        opened, closed, change = replay(w), replay(w + "0"), replay(w, flip=r)
        self.assertEqual(change.edit, (235 + 1677*r, 533*r + 6))
        self.assertEqual(change.samples[:4*r], opened.samples[:4*r])
        self.assertEqual(change.samples[4*r:], closed.samples[4*r:])
        self.assertIsNone(change.alarm)

    def test_all_active_commands(self):
        r = 2
        w = "1010" * r
        baseline = replay(w)
        for j in range(2*r):
            altered = replay(w, flip=j)
            self.assertIsNone(altered.alarm)
            self.assertEqual(altered.samples[:4*j], baseline.samples[:4*j])
            if j:
                self.assertEqual(altered.samples[4*j].tape, "0" + "10"*j)
                self.assertEqual([s.printed for s in altered.samples[4*j:4*j+2]], ["", "10"])
                self.assertEqual([s.printed for s in baseline.samples[4*j:4*j+2]], ["10", ""])

    def test_supported_words(self):
        self.assertEqual(read_input(""), (0, 0))
        for w in ("0", "101", "101011", "0101", "101000", "10101"):
            with self.assertRaises(ValueError):
                read_input(w)


if __name__ == "__main__":
    unittest.main()
