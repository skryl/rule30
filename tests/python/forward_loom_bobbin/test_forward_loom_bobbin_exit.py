from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import HIGH, frame
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import key
from research.forward_loom_bobbin.exit.forward_loom_bobbin_exit import (
    PACKETS, PATH, Profile, child, cleanup, packets, replay, residual,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES


class TestExit(TestCase):
    def test_compressed_keys_match_literal_words(self):
        for p, q in product(range(5), repeat=2):
            for word in ("", "0", "1123433", "23401", "432103", "204443012"):
                code = key(p, q, word)
                profile = Profile.of(word).key(p, q)
                self.assertEqual(profile, Profile.of(code))
                self.assertEqual(profile.span(), sum(len(TABLE[int(c)]) for c in code))
                self.assertEqual(send(p, tuple(map(int, code))), (q, tuple(map(int, word))))

    def test_banks(self):
        u, v = "02433104", "431021003"
        west, east = packets()
        summary = Profile.of(u).encode(west).join(Profile.of(v).encode(east))
        code = "".join(PACKETS[b][int(d)] for b, w in enumerate((u, v)) for d in w)
        self.assertEqual(summary, Profile.of(code))
        for path, text in zip(PATH, (u, v)):
            w = tuple(map(int, code))
            for p in path:
                q, w = send(p, w)
                self.assertEqual(p, q)
            self.assertEqual(w, tuple(map(int, text)))

    def test_conditional_phase_from_single_generated_bit(self):
        x, y = frame("01"), frame("11")
        self.assertEqual(sum(a != b for a, b in zip(x, y)), 2)
        for a, w in enumerate((x, y)):
            for p in PHASES:
                w = child(p, w)
            self.assertEqual(int(w[HIGH[0]]), a)
            for b in range(2):
                changed = w[:HIGH[0]]+str(b)+w[HIGH[0]+1:]
                self.assertEqual(scan(4, child(1, changed)).write, 1+b)

    def test_cleanup_and_clock(self):
        for a in range(2):
            w = frame(f"{a}1")
            for p in (*PHASES, 1):
                w = child(p, w)
            for p, q in zip((4, *PATH[a]), PATH[a]):
                state = scan(p, w)
                self.assertEqual(state.write, q)
                w = child(p, w)
            self.assertEqual(state.ones, residual(a))
        x, y = "10000", ""
        run = [replay(1, x, y, a) for a in range(2)]
        self.assertEqual([r.cleanup for r in run], [110, 121])
        self.assertEqual([r.target for r in run], [x, y])
        self.assertEqual(run[0].cells, 30599195803498860358876653125318362346134)
        self.assertEqual(run[0].cells, run[1].cells)
        self.assertEqual([r.rows[-1].high_command for r in run],
                         [57045917512445508616582503704293200903113]*2)
        self.assertEqual([r.phase for r in run[0].rows], [2, 2, 2, 3])
        self.assertEqual([r.pair for r in run[0].rows], ["01", "10", "11", "00"])
        self.assertEqual([r.pair for r in run[1].rows], ["11", "00", "01", "10"])

    def test_more_rounds_and_other_targets(self):
        run = replay(3, "", "011001101", 1)
        self.assertEqual([r.pair for r in run.rows], ["11", "00", "01", "10"]*3)
        self.assertEqual([r.phase for r in run.rows], [2]*11+[3])
        self.assertEqual(run.target, "011001101")
        with self.assertRaises(ValueError):
            replay(0, "", "", 1)
        with self.assertRaises(ValueError):
            replay(1, "", "", 2)
        with self.assertRaises(ValueError):
            cleanup(0, "2")
