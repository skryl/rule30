from itertools import islice
from pathlib import Path
import re
import unittest

from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two_feedback.full.two_feedback_search import path
from research.two.five_receiver.two_five_receiver import GATES, RECEIVER, legal, profile, program, replay, series


class ReceiverTest(unittest.TestCase):
    def test_exact_catalogue(self):
        lean = Path(__file__).resolve().parents[1] / "Rule30"
        source = (lean / "TwoFiveGates.lean").read_text()
        entries = re.findall(r"\((0x[0-9a-f]+),⟨(\d+),(\d+),(\d+),(\d+)⟩\)", source)
        self.assertEqual(len(entries), 24)
        self.assertEqual(GATES, {int(m, 16): tuple(map(int, op)) for m, *op in entries})
        self.assertEqual(set(GATES), set(filter(legal, range(256))))
        for m, (t, w, q, cut) in GATES.items():
            reach = 2*t-w
            extra = 2*cut-w
            for v in range(1 << max(3, reach+1)):
                self.assertEqual(_evolve((v << w) | q, t) & 1, m >> (v & 7) & 1)
            for a in range(1 << extra):
                x = (q << extra) | a
                base = _evolve(x, cut)
                for b in range(1 << reach):
                    y = _evolve(x | (b << (w+extra)), cut)
                    self.assertEqual((base ^ y) & ((1 << reach)-1), 0)

    def test_any_tail(self):
        for b in (0, 1):
            z, width = b, 1
            for q in RECEIVER:
                rows, sizes, _ = path((z << 19) | q, width+19, 13)
                z, width = rows[-1], sizes[-1]
            self.assertGreaterEqual(width, 8)
            self.assertEqual(z & 255, PACKETS[4*b])

    def test_stationary(self):
        for data in [0, 1 << 64, 0xB14F]:
            obs = tuple(series(data, 26))
            values = profile(data).cone(0, 2, 286)
            raw = tuple(a+2*b+4*c for a, b, c in islice(values, 0, None, 11))
            self.assertEqual(obs, raw)
            self.assertFalse(any(a & b & 1 for a, b in zip(obs, obs[1:])))
        for bit in (0, 1):
            data = bit << 64
            out = replay(program(26), data)
            self.assertEqual(out.triples, tuple(series(data, 26)))
            self.assertEqual(out.bit, 1-bit)
            self.assertEqual(out.hits, (out.date,) if bit else ())

    def test_one_cone(self):
        for mask in (0x01, 0xB8, 0xFE):
            p = program(0, mask)
            for data in range(8):
                out = replay(p, data | (0xAD << 3), right="101")
                self.assertEqual(out.triples, (data,))
                self.assertEqual(out.bit, (mask >> data) & 1)
                self.assertEqual(out.states, (4*out.bit,))
                self.assertEqual(out.hits, () if out.bit else (out.date,))

    def test_gate_edit_and_maps(self):
        maps = [(2, 2, 1, 0, 3), (4, 4, 1, 0, 2)]
        p = program(7, 0x47, maps)
        for data in (0, 0x12D6, 1 << 64):
            for edit in (False, True):
                out = replay(p, data, edit=edit)
                self.assertEqual(out.triples, tuple(series(data, 7)))
                self.assertEqual(out.bit, 0x47 >> out.triples[-1] & 1)
                expected = [4*(out.bit ^ edit)]
                for f in maps:
                    expected.append(f[expected[-1]])
                self.assertEqual(out.states, tuple(expected))
                self.assertEqual(out.hits, (out.date,) if expected[-1] == 0 else ())


if __name__ == "__main__":
    unittest.main()
