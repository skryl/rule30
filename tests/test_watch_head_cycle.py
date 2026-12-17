from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head.cycle.watch_head_cycle import INPUTS, check_loop, command, install, replay, tap
from research.watch_head.siren.watch_head_siren import LEFT


class StationaryCycle(TestCase):
    def test_shared_prefix_and_program(self):
        rows = [install(w) for w in INPUTS]
        self.assertEqual(len({r.data for r in rows}), 7)
        self.assertEqual(len({r.data[:47] for r in rows}), 1)
        for r in rows:
            self.assertEqual((r.start, len(r.data), r.left, r.right), (1, 64, LEFT, "0"))
            _, headers = sample(r, [(t, 64 + t, 2) for t in (0, 1, 29, 129, 2433)])
            self.assertEqual(headers, ["10"] * 5)
        for w in ["01?", "001", "2"]:
            with self.assertRaises(ValueError):
                install(w)

    def test_ordinary_orbits(self):
        runs = [replay(w)[1] for w in INPUTS]
        self.assertEqual([r.raw for r in runs], [2759, 1879, 1759, 3059, 7179, 3059, 6259])
        self.assertEqual([r.safe for r in runs], [3140, 2220, None, 4780, None, 3330, None])
        self.assertEqual([r.first for r in runs], [None, None, 2140, None, 12186, None, 16670])
        for r in runs:
            t, word = command(r.word)
            self.assertEqual(r.first is not None, word.startswith("1"))
            if r.first is not None:
                self.assertLess(t, r.first)

    def test_senders(self):
        self.assertEqual(list(map(tap, INPUTS)), [
            None, (3, 60, "0"), (305, 362, "1"), (3, 60, "0"), (3, 60, "1"),
            (2433, 2490, "0"), (2433, 2490, "1")])
        for word, before, after in [("1", 289, 305), ("11", 2417, 2433)]:
            _, (a, b) = sample(install(word), [(t, t + 57, 8) for t in (before, after)])
            self.assertEqual(a[1:], b[1:])
            self.assertEqual(a[0] + b[0], "01")

    def test_diagnostic_flips(self):
        for w in ["", "0"]:
            with self.assertRaises(ValueError):
                replay(w, True)
        rows = [replay(w, True)[1] for w in INPUTS[2:]]
        self.assertEqual([r.first for r in rows], [None, 330, None, None, None])
        self.assertEqual([r.safe for r in rows], [5520, None, 15980, 3330, 29130])

    def test_productive_loop(self):
        self.assertEqual(list(check_loop(3)), [(0, 2433), (2457, 158169), (159705, 10125273)])
        self.assertEqual(len(list(check_loop(1024))), 1024)

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native_matches_scalar(self):
        for w in INPUTS:
            for edit in ([False, True] if command(w)[1] else [False]):
                self.assertEqual(replay(w, edit, "scalar")[1], replay(w, edit)[1])
