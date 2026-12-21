from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_wave as wave


class WaveTest(TestCase):
    def test_reverse(self):
        bits = wave.BODY
        for v in (wave.CLOCK, wave.START+wave.initial(), "01221000122"):
            out, past = wave.rewind(bits, v)
            chronological, end = wave.prime._feed(
                len(bits), int(past[::-1], 2), tuple(map(int, v[::-1])))
            self.assertEqual("".join(map(str, chronological)), out[::-1])
            self.assertEqual(end, int(bits[::-1], 2))

    def test_closure(self):
        graph = wave.closure()
        self.assertEqual(wave.initial(), "2002022102122")
        self.assertEqual((len(graph), sum(map(len, graph.values()))), (287, 2478))
        for u, successors in graph.items():
            self.assertTrue(successors)
            self.assertTrue(successors <= graph.keys())
            out, bits = wave.rewind(wave.BODY, wave.START+u)
            for v in ("2"*12, "012010201220", wave.CLOCK):
                actual, _ = wave.rewind(bits, v)
                self.assertIn(out[-1]+actual, successors)
