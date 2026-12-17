import unittest
from itertools import product

from research.compass_growth.counter_race_pair_tag_shift_payload.compass_growth_counter_race_pair_tag_shift_payload import (
    A, B, PROGRAM, Layout, encode, interrupt, observe, propagates, replay, strip,
)
from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import raw, tape
from research.general.orbits.orbits import sample


class TestShiftPayload(unittest.TestCase):
    def test_all_small_words(self):
        for length in range(1, 6):
            for word in map("".join, product("01", repeat=length)):
                layout = Layout(0, word)
                for marked in (False, True):
                    trial = replay(0, word, marked, laps=2)
                    self.assertEqual(tuple(observe(trial.streams)), trial.reports)
                    self.assertEqual(trial.alarms, (None, None) if marked else
                                     (layout.stop+8, layout.stop+11))
                    if not marked:
                        self.assertEqual(len(trial.items), 12*(layout.count+11))
                        self.assertEqual(trial.reports[-1], "")
                    else:
                        self.assertGreater(len(trial.items), 12*(layout.count+11))
                    for j, x in enumerate(word):
                        start = 22*j
                        self.assertEqual(trial.streams[1][start+1], x)
                        self.assertEqual(trial.streams[2][start+layout.gap+1], x)
                        put, get = 12*j+4+int(x), 12*(layout.count+j)+2+int(marked)
                        self.assertEqual(trial.items[put][1], "1")
                        self.assertEqual(PROGRAM.rules[put % 12], (B if int(x) else A)+A)
                        self.assertEqual(trial.items[get][1:], (x, (put, 2)))

    def test_independent_source(self):
        for n, payload in ((0, "1"), (0, "00110"), (1, "11110000")):
            layout = Layout(n, payload)
            for marked in (False, True):
                trial = replay(n, payload, marked, laps=70, backend="python")
                log = PROGRAM.states(layout.word(marked), len(trial.items))
                for i, (p, tape_now) in enumerate(log):
                    self.assertEqual(p, i % 12)
                    if i < len(trial.items):
                        self.assertEqual(trial.items[i][:2], (8+11*(i//6)+i % 6, tape_now[0]))
                    else:
                        self.assertEqual(bool(tape_now), marked)
                self.assertEqual(i, len(trial.items))

    def test_installation(self):
        for marked in (False, True):
            layout = Layout(0, "00101")
            board = encode(layout, marked)
            self.assertEqual(board.start+len(board.data), layout.port+1)
            self.assertTrue(all(board[i] == 0 for i in range(layout.port+1, layout.far+80)))
            z = raw(tape(0, 0 if marked else None))
            lo, hi = board.start-300, layout.port-layout.span
            _, (wanted,) = sample(z, [(92+22*len(layout.payload), lo, hi-lo+1)], "python")
            self.assertEqual(wanted, "".join(str(board[i]) for i in range(lo, hi+1)))
            other = encode(Layout(0, "11010"), marked)
            self.assertEqual(board.data[:-layout.span], other.data[:-layout.span])
            self.assertNotEqual(board.data[-layout.span:], other.data[-layout.span:])

    def test_ignored_filler(self):
        words = [strip(Layout(0, w)) for w in ("00", "01", "10", "11")]
        self.assertEqual({w[3:22] for w in words}, {"0110000000000100100"})
        self.assertTrue(all(propagates(w, 198) for w in words))
        self.assertFalse(propagates("100"+"0"*19+"101", 198))
        for prefix in ("0010", "1001", "1111"):
            a, b = (strip(Layout(0, prefix+x)) for x in "01")
            self.assertEqual(a[:-2], b[:-2])
            self.assertNotEqual(a[-2], b[-2])

    def test_in_flight(self):
        for word in ("1", "01", "10101"):
            layout = Layout(0, word)
            for marked in (False, True):
                for j, x in enumerate(word):
                    for d in (layout.gap//2+8, layout.gap-1, layout.gap):
                        change = interrupt(0, word, j, marked, distance=d)
                        self.assertEqual(change.edit, (22*j+1+d, layout.port+d))
                        self.assertGreater(change.edit[0], 22*j+13)
                        self.assertEqual(change.arrival, layout.gap+22*j+1)
                        self.assertEqual(change.report, change.arrival+9+int(marked))
                        self.assertEqual(change.old, x)
                        self.assertNotEqual(change.new, x)
        self.assertEqual(interrupt(0, "10101", 2, True),
                         interrupt(0, "10101", 2, True, backend="python"))

    def test_reject(self):
        for n, w in ((0, ""), (0, "000000"), (-1, "1"), (0, "2")):
            with self.assertRaises(ValueError):
                Layout(n, w)
        with self.assertRaises(ValueError):
            interrupt(0, "10", 1, distance=5)
        with self.assertRaises(ValueError):
            interrupt(0, "0", 1)


if __name__ == "__main__":
    unittest.main()
