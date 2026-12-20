"""Independent Rule 30 trajectories for the fixed-clock write certificate."""

from pathlib import Path
import re
from random import Random
import unittest

from research.general.grid_revisit import grid_revisit as gr
from research.general.grid_wire import grid_wire as wire


class Revisit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.example = gr.build()

    def test_demo(self):
        output = gr.replay(self.example)
        self.assertEqual([t for t, _, _ in output], list(range(143, 1024, 16)))
        bits = "".join(str(a) for _, a, _ in output)
        self.assertEqual(int(bits, 2).to_bytes(7, "big"), b"RULE 30")
        self.assertTrue(all(a ^ b for _, a, b in output))

    def test_kernel_seed(self):
        demo = Path(gr.__file__).resolve().parents[3] / "Rule30" / "GridRevisitDemo.lean"
        packed = int(re.search(r"def base : Nat := (0x[0-9a-f]+)", demo.read_text())[1], 16)
        for record, mask in [(gr.ACTIVE, 0), (gr.HELD, 1 << 946)]:
            row = gr.initial(record, self.example.suffix)
            word = sum(row(i) << (i + 1022) for i in range(-1022, 1025))
            self.assertEqual(word, packed ^ mask)
            for j in range(1025, 1120):
                self.assertEqual(row(j), int(j % 7 == 0))
                self.assertEqual(row(-j), int(j % 7 == 0))

    def test_generated_outputs_reused(self):
        trial = self.example
        times = set(trial.dates())
        row = gr.initial(trial.active, trial.suffix)
        hits = 0
        for t, x in enumerate(wire.run(row, max(times) + 2, -2, 6)):
            if t - 2 in times:
                hits += 1
                self.assertEqual(x[2], 1)
                self.assertNotEqual(x.advance(2)[1], x.flip(1).advance(2)[1])
        self.assertEqual(hits, 56)

    def test_control_intervention(self):
        trial = self.example
        dates = set(trial.dates())
        for source in (trial.active, trial.held):
            for t, x in enumerate(wire.run(gr.initial(source, trial.suffix), max(dates), -4, 6)):
                if t in dates:
                    y = x.flip(3)
                    self.assertNotEqual(x.step()[2], y.step()[2])
                    self.assertNotEqual(x.advance(2)[1], y.advance(2)[1])

    def test_ray_search(self):
        rng = Random(143)
        for end in (0, 1, 2, 16, 67, 225):
            mask = (1 << (end + 1)) - 1
            cut = -12
            row = wire.carrier("".join(rng.choices("01", k=70)))
            traces = gr.rays(row, cut, end)
            for site in range(cut, cut - 30, -1):
                traces = gr.advance(traces, row(site), mask)
                self.assertEqual(traces, gr.rays(row, site - 1, end))

    def test_alternate_words(self):
        for x, y in (("1", "0"), ("1" * 89, "0" * 89)):
            a = gr.build("110", x, y)
            b = gr.build("110111100", x, y)
            self.assertTrue(b.suffix.startswith(a.suffix))
            self.assertEqual(gr.replay(a), gr.replay(b)[:3])

    def test_search_limits(self):
        for args in (("",), ("1", "1", "1"), ("x",), ("1", "1", "00")):
            with self.assertRaises(ValueError):
                gr.build(*args)
        with self.assertRaises(LookupError):
            gr.build("00", spacing=5)


if __name__ == "__main__":
    unittest.main()
