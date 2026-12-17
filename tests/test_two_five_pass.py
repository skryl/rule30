import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_pass.two_five_pass import LEADING, OVERRIDE, READER, RESULT, WORDS, Pass, replay, tape

FAST = INVERSE_EXE.is_file() and EXE.is_file()


class PassTest(unittest.TestCase):
    def test_word_and_reader(self):
        for i, w in enumerate(WORDS):
            d, b = divmod(i, 2)
            for suffix in range(128):
                low = evolve(4882+((b+2+4*suffix) << 16), 8)
                high = evolve(4882+64*(d % 2)+8*(d//2)+(low << 16), 8)
                self.assertEqual(high & 511, w)
            for suffix in (0, 1, 166, 0xaaaaa, 0x7fffff):
                x = w+(suffix << 9)
                for op in READER:
                    x = evolve((x << 19)+op, 13)
                self.assertEqual(x & 255, PACKETS[RESULT[i]])
            self.assertEqual(LEADING[RESULT[i]], (d-b) % 4)
            self.assertEqual(RESULT[i] == 1, d < b)

    def test_sizes(self):
        for n in (*range(256), 4**58, 4**80-1, 4**3000):
            p = Pass.of_nat(n)
            self.assertEqual(p.ordinary, n)
            self.assertEqual(p.period, 132+p.pad+p.debit.ticks+39)
            self.assertEqual(p.period, 190+2*p.pad+p.debit.cells+57)
            self.assertGreaterEqual(p.pad, 0)
        for args in ((0, 4, 0), (1, 1, 4), (0, 0, 0, 32), (-1, 0, 0)):
            with self.assertRaises(ValueError):
                Pass(*args)

    def check(self, p, r, s, *, edited=False):
        self.assertEqual(r.state, s)
        self.assertEqual(r.issued, (p.mask >> s) & 1)
        self.assertEqual(r.trigger, 1-r.issued)
        self.assertEqual(r.opened, p.debit.a)
        self.assertEqual(r.closed, (r.opened-r.trigger) % 4**(p.k+3))
        self.assertEqual(r.raw & 1, int(r.opened < r.trigger))
        k = 2*p.hi+int(p.lo == 0 and r.trigger)
        self.assertEqual(r.raw, WORDS[k])
        self.assertEqual(r.next_state, RESULT[k ^ int(edited)])
        if not edited:
            self.assertEqual(r.closed // (4*p.span), LEADING[r.next_state])
            self.assertEqual((p.ordinary-r.trigger) % (4*p.span) // p.span, LEADING[r.next_state])
            self.assertEqual(r.next_state == 1, r.opened < r.trigger)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_five_outcomes(self):
        outcomes = set()
        for d in range(4):
            p = Pass(1, 0, d, 0b10101)
            for s in range(5):
                r, = replay([p], s, right="110010")
                self.check(p, r, s)
                outcomes.add(r.next_state)
        self.assertEqual(outcomes, set(range(5)))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_all_selectors(self):
        for mask in range(32):
            p = Pass(0, 2, 3, mask)
            for s in range(5):
                r, = replay([p], s, right="101")
                self.check(p, r, s)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_widths_and_single_edit(self):
        seq = tuple(Pass(k, 0, 1) for k in (0, 57, 13, 56, 2))
        self.assertTrue(tape(seq).endswith(tape(seq[:3])))
        x = replay(seq)
        y = replay(seq, edit=1)
        self.assertEqual([r.next_state for r in x], [4, 0, 4, 0, 4])
        self.assertEqual([r.next_state for r in y], [4, 4, 0, 4, 0])
        self.assertEqual(x[1].raw, y[1].raw)
        for i, p in enumerate(seq):
            self.assertEqual(x[i].tick, 6621*(i+1))
            self.assertEqual(x[i].raw & 9, 0)
            self.check(p, x[i], x[i-1].next_state if i else 0)
            self.check(p, y[i], y[i-1].next_state if i else 0, edited=i == 1)
            if i >= 2:
                self.assertEqual(abs(x[i].closed-y[i].closed), 1)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_reissue(self):
        seq = (Pass(2, 0, 1), Pass(0, 0, 2, 0b10110))
        for s in (0, 4):
            for target, m in enumerate(OVERRIDE):
                first, second = replay(seq, s, edit=0, literal=m)
                self.assertEqual(first.next_state, target)
                self.check(seq[1], second, target)
            self.assertEqual(replay(seq, s), replay(seq, s, edit=0, literal=1))


if __name__ == "__main__":
    unittest.main()
