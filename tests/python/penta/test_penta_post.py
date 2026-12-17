import unittest

from research.compass_queue.overview.compass_queue import header
from research.penta.post.penta_post import load, observe, polarity, seed, trace
from research.general.rule30.rule30 import Program, compile_trace, words


class Post(unittest.TestCase):
    def test_reconstruction(self):
        for west in words(5):
            row = compile_trace(west)
            self.assertEqual(trace(row, len(west))[:-1], west)
            for d in range(len(west)):
                for t in (0, d, 1, 3, 12):
                    actual = list(row.cone(t-d, t-d, t))[-1][0]
                    self.assertEqual(int(west[d]) ^ polarity(west[:d], t), actual)

    def test_load(self):
        for word in words(4):
            for tag in ("0", "110"):
                row = seed(word, tag)
                samples = trace(row, 32)
                self.assertEqual(samples.find("1"), len(word))
                self.assertIsNone(load(samples[:-row.start], tag))
                self.assertEqual(load(samples[:1-row.start], tag), word)
                self.assertEqual(load(samples, tag), word)

    def test_live(self):
        p = Program(("01", ""))
        samples = trace(seed("1"), 80)
        readings = list(observe(p, samples))
        self.assertEqual([(r.crossing, r.target) for r in readings],
                         [(29, 1281), (30, 1025), (34, 57345),
                          (39, 55297), (42, 81921), (44, 65537)])
        self.assertEqual([r.value for r in readings], [1, 0, 0, 0, 1, 0])
        for i, r in enumerate(readings):
            self.assertEqual(list(observe(p, samples[:r.crossing])), readings[:i])
            self.assertEqual(list(observe(p, samples[:1+r.crossing])), readings[:1+i])
            self.assertEqual(r.mask, polarity(samples[:r.crossing], r.target))
            self.assertEqual(r.raw, polarity(samples[:r.crossing], 0))

    def test_ordinary(self):
        for p in (Program(("",)), Program(("1",))):
            for tag in {"0", header(p)}:
                for w in words(2):
                    samples = trace(seed(w, tag), 80)
                    readings = list(observe(p, samples, tag, 3))
                    states = list(p.states(w, 2))
                    self.assertEqual(len(readings), 6)
                    for r in readings:
                        tape = states[r.command][1] if r.command < len(states) else ""
                        expected = tape.startswith("1") if r.kind == "head" else not tape
                        self.assertEqual(r.value, expected)


if __name__ == "__main__":
    unittest.main()
