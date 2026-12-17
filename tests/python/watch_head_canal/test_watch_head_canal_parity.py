from pathlib import Path
from unittest import TestCase, skipUnless

from research.compass_queue.overview.compass_queue import launch
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words
from research.watch_head_canal.overview.watch_head_canal import verify_safe
from research.watch_head_canal.parity.watch_head_canal_parity import (
    HIGH, SHELL, fit_trace, install, latch, parity, physical, select,
)


class CanalParity(TestCase):
    def test_certificate(self):
        verify_safe()
        data = (Path(__file__).resolve().parents[3] / "Rule30" /
                "WatchHeadCanalLatch.lean").read_text()
        pos = 0
        self.assertEqual(HIGH ^ SHELL, 1 << 30)
        for active, length in ((True, 56), (False, 45)):
            entries = list(latch(active))
            self.assertEqual(len(entries), length)
            for k, values in entries:
                low = values[0] % (1 << (k-6))
                endings = ",".join(str(x >> (k-6)) for x in values)
                row = f"⟨{k-6},{hex(low)},[{endings}]⟩"
                pos = data.index(row, pos)+len(row)

    def test_passes(self):
        for rules in (("1",), ("",), ("0", "11", "", "1"), ("11", "0"), ("", "0")):
            p = Program(rules)
            for w in words(6):
                for rounds in (1, 2):
                    s = select(p, w, rounds=rounds)
                    states = list(p.states(w, s.count))
                    self.assertEqual(len(states), s.count+1)
                    self.assertEqual(s.strobe, launch(3*s.count, states[-1][1])-launch(0, w))
                    if rounds == 1:
                        self.assertEqual(s.count, len(w))
                    else:
                        self.assertEqual(s.count, len(w)+len(states[len(w)][1]))

    def test_parity(self):
        for w in words(8):
            s, previous, first = parity(w, 3)
            self.assertGreaterEqual(s.count, 12*len(w)+6)
            self.assertGreaterEqual(previous, 3*len(w)+2)
            self.assertEqual(first is not None, bool(w.count("1") % 2))
        self.assertEqual(parity("1")[2], 1100122488117918731484529340)

    def test_finite_inverse(self):
        for k in (3, 8, 11, 16):
            for key in range(4):
                for end in (0, 4, (1 << k)-1):
                    x = fit_trace([key], end, k) | key << k
                    self.assertEqual((x ^ (x >> 1 | x >> 2)) % (1 << k), end)

    def test_ordinary_small(self):
        p = Program(("",))
        s = select(p, "11", 2)
        self.assertEqual(s.time, 18)
        for edit in (False, True):
            actual = physical(p, "11", 2, 2, "python", edit, True)
            self.assertEqual(actual[1:], (18, 55 if edit else None, s.arrival if edit else None))
        for edit in (False, True):
            actual = physical(Program(("1",)), "01", backend="python", edit=edit)
            self.assertEqual(actual[1:], (1580, None if edit else 55, None))

    @skipUnless(EXE.is_file(), "native replay")
    def test_ordinary_full(self):
        p = Program(("1",))
        self.assertEqual(physical(p, "01", full=True)[1:], (1580, 55, 206100))
        self.assertEqual(physical(p, "01", full=True, edit=True)[1:], (1580, None, None))
        for edit in (False, True):
            args = Program(("",)), "11", 2, 2
            result = physical(*args, "python", edit, True)[1:]
            for backend in ("scalar", "auto"):
                self.assertEqual(physical(*args, backend, edit, True)[1:], result)

    def test_domain(self):
        p = Program(("1",))
        for n, rounds in ((-1, 1), (0, 3)):
            with self.assertRaises(ValueError):
                select(p, "11", n, rounds)
        with self.assertRaises(ValueError):
            install(select(p, "", 0, 1), "")
