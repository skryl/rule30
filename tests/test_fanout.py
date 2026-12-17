"""Clock search, counter phases, and two independent laboratory readouts."""
import json
import unittest

from research.general.counter.fanout import Code, ROOT, code, search
from research.general.rule30.rule30 import words


def reference(n, width):
    """A Boolean row per phase, without machine-word packing."""
    def step(x):
        return [a ^ (b | c) for a, b, c in zip([0, 0]+x, [0]+x, x)]

    clocks = []
    for i in range(n):
        p = 1 << i
        xs = [[1]+[0]*(width-1)]
        for _ in range(p):
            xs.append(step(xs[-1]))
        j, start = None, 0
        for t in range(width*p+1):
            current = next((k for k, (u, v) in enumerate(zip(xs[0], xs[-1])) if u != v), None)
            if current is None:
                clocks.append(dict(delay=p, tick=t, site=None))
                return clocks
            if current != j:
                j, start = current, t
            if t-start == p:
                clocks.append(dict(delay=p, tick=start, site=j))
                break
            xs = xs[1:]+[step(xs[-1])]
        else:
            raise AssertionError("neither a cutoff nor a stable difference")
    return clocks


class FanoutTests(unittest.TestCase):
    def test_widths(self):
        for width in [1, 3, 4, 8, 9, 29, 30, 63, 64, 65, 257, 400, 401, 513]:
            expected = reference(4, width)
            for backend in ("auto", "scalar"):
                self.assertEqual(search(4, width, backend)["clocks"], expected)
        with self.assertRaises(ValueError):
            Code(search(4, 400)["clocks"])

    def test_search(self):
        recorded = json.loads((ROOT / "results/clocks.json").read_text())
        self.assertEqual(recorded["clocks"][:5], search(5, 90000)["clocks"])
        self.assertIsNone(recorded["clocks"][5]["site"])
        self.assertEqual(code(4).taps, (3, 8, 29, 400))
        self.assertEqual(code(5).width, 87868)

    def test_counter(self):
        for word in words(4):
            c = code(len(word))
            row = c.encode(word)
            self.assertEqual("".join(row.data[i] for i in c.taps), word)
            self.assertTrue(row.data.startswith(code(len(word[:-1])).encode(word[:-1]).data))
            vals = [c.observe(word, t)[0] for t in range(c.period)]
            self.assertEqual(len(set(vals)), c.period)
            self.assertEqual(c.observe(word, c.period)[0], word)
            for i in range(len(word)):
                for t in range(c.period):
                    a, b = vals[t], vals[(t+2**i) % c.period]
                    self.assertEqual(a[:i], b[:i])
                    self.assertNotEqual(a[i], b[i])

    def test_lab(self):
        for word in list(words(3))+["0110", "1101"]:
            c = code(len(word))
            ticks = 2*c.period+c.width//2
            for t, row in enumerate(c.encode(word).cone(-ticks, ticks+c.width-1, ticks)):
                left = "".join(str(row[ticks-t+i]) for i in c.taps)
                right = "".join(map(str, row[ticks+t:ticks+t+c.width]))
                self.assertEqual((left, right), c.observe(word, t))
                self.assertEqual(c.decode_left(left, t), word)
                if t < 20 or t == ticks:
                    self.assertEqual(c.decode_right(right, t), word)

    def test_literal_copies(self):
        for word in words(2):
            c = code(len(word))
            t = 2**c.width
            x = c.encode(word)
            row = next(bits for i, bits in enumerate(x.cone(-t, t+c.width-1, t)) if i == t)
            self.assertEqual(row[:c.width], tuple(map(int, x.data)))
            self.assertEqual(row[-c.width:], row[:c.width])
