import unittest
from itertools import product

from research.tempo.field_duo import compass_bell_crest_tempo_field_duo as duo
from research.compass_bell.crest_tempo_field_tap import compass_bell_crest_tempo_field_tap as tap
from research.compass_queue.flare_focus.compass_queue_flare_focus import APPEND, layout
from research.general.orbits.orbits import EXE, sample


class DuoTests(unittest.TestCase):
    def test_independent_cells(self):
        for n in (0, 1, 19):
            def bits(a, b):
                data = duo.encode(a, b, n).data
                self.assertEqual(len(data), 16951+2*n)
                return int(data[::-1], 2)
            for a, b in product(range(2), repeat=2):
                self.assertEqual(bits(a, b) ^ bits(1-a, b), 1 << (duo.HIGH-9))
                self.assertEqual(bits(a, b) ^ bits(a, 1-b), 1 << (duo.LOW-9))

    def test_controls(self):
        for a, b, e, f in product(range(2), repeat=4):
            row = duo.encode(a, b, 2)
            duo.controls(row, a, b, e, f, backend="python")
            if not e and not f:
                duo.controls(row, a, b, e, f, raw=True, backend="python")

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_oscillator(self):
        for a, b in product(range(2), repeat=2):
            n = a+2*b
            for e, f, raw, hit in [(0, 0, 0, a | b), (1, 0, 0, (1-a) | b),
                                   (0, 1, 0, a | (1-b)), (1, 1, 0, 1-b),
                                   (0, 0, 1, a | (1-b))]:
                observed = duo.replay(a, b, n, e=e, f=f, raw=raw)
                self.assertEqual((observed.missing, observed.alarm),
                                 (33754, 33755) if hit else (None, None))

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_arbitrary_launch(self):
        g = layout(APPEND, "1", "")
        t = g.plan.opening
        j = 159+104*(t+24)
        d = 314+209*(t+24)
        for enabled in (True, False):
            row = tap.encode(g, enabled)
            for flips, hit in [([], enabled), ([(t+7, j+1)], not enabled),
                               ([(t+15, j)], False)]:
                _, y = sample(row, [(i, 2, 1) for i in range(d+23)], flips=flips)
                self.assertEqual("".join(y[:11]), duo.WORD)
                first = next((i for i in range(11, len(y)) if y[i] != y[i-11]), None)
                self.assertEqual(first, d if hit else None)
                if hit:
                    self.assertEqual(y[first], "0")
