from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, cone, sample
from research.watch_head.twin.watch_head_twin import (
    HEAD, PAIRS, PROGRAM, decode, destination, encode, index, replay, tape,
)
from research.watch_head.siren.watch_head_siren import LEFT


class Twin(TestCase):
    def test_two_independent_source_letters(self):
        for n in range(25):
            words = [tape(n, p) for p in PAIRS]
            self.assertEqual(len(set(words)), 4)
            self.assertNotEqual(index(n, 0), index(n, 1))
            for p, w in zip(PAIRS, words):
                self.assertEqual(w[index(n, 0)] + w[index(n, 1)], p)
                self.assertEqual(len(w), 4*n+2)
                self.assertEqual(tape(5*n+2, p),
                                 "".join("10000" if c == "1" else "00010" for c in w))
            for column in zip(*words):
                self.assertIn(column[0], column[1:3])
        for n in (0, 2, 12, 62):
            self.assertEqual(index(n, 0), 0)
            self.assertEqual(index(n, 1), 2*n+1)

    def test_return(self):
        self.assertEqual(HEAD, 55)
        for p in PAIRS:
            for n in (0, 1, 2):
                x = encode(tape(n, p))
                self.assertEqual((x.start, len(x.data)), (1-155*n, 70+145*n))
                self.assertEqual((x.left, x.right), (LEFT, "0"))
                self.assertEqual(sample(x, [(10*n, 1, 70)], "python")[1],
                                 [destination(p)])
                earlier = encode(tape(5*n+2, p))
                full = cone(x, x.start-155, 100)
                windows = [(10*(4*n+2), x.start-155, len(full))]
                self.assertEqual(sample(earlier, windows, "python")[1], [full])

    def test_edge_readout(self):
        for p in PAIRS:
            data = tape(12, p)
            x = encode(data)
            right = 70-120
            self.assertEqual(decode(right, cone(x, right-22, right+1)), (0, data))
            states = list(PROGRAM.states(data, 62))
            self.assertEqual(states[60], (0, p))
            self.assertEqual(states[62], (2, p.replace("0", "")))

    def test_scope(self):
        for other in ("", "1", "000", "0100", "000000", "011x"):
            with self.assertRaises(ValueError):
                encode(other)
        with self.assertRaises(ValueError):
            replay("00", True)

    @skipUnless(EXE.is_file(), "native replay")
    def test_generated_marks(self):
        cases = (("00", None, None, None), ("01", 1580, 9090, (1580, 1628)),
                 ("10", 1636, 11230, (1540, 1588)), ("11", 13860, 14210, (1540, 1588)))
        for p, mark, alarm, sender in cases:
            for n in (0, 2, 12):
                _, r = replay(tape(n, p))
                self.assertEqual((r.prior_appends, r.launch), (n, 10*n))
                self.assertEqual(r.mark_step, 5*n+2 if mark else None)
                self.assertEqual(r.mark_time, 10*n+mark if mark else None)
                self.assertEqual(r.first_alarm, 10*n+alarm if alarm else None)
                self.assertEqual(r.stable, None if mark else 10*n+2730)
                self.assertEqual(r.sender, (10*n+sender[0], sender[1]) if sender else None)
                self.assertIsNotNone(r.flag)
                if n:
                    self.assertLess(r.early_01, 10*n)

    @skipUnless(EXE.is_file(), "native replay")
    def test_sender(self):
        for p, silence in (("01", 16010), ("10", 9720), ("11", 20780)):
            _, edited = replay(tape(2, p), True, "scalar")
            self.assertEqual(edited.stable, 20+silence)
            self.assertIsNone(edited.first_alarm)
