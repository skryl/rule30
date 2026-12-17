import itertools
from pathlib import Path
import tempfile
import unittest

from research.compass_queue.overview.compass_queue import body
from research.penta.path.penta_path import dry, logged, site, verify
from research.penta.visits.penta_visits import compile_runner, gather
from research.general.rule30.rule30 import Program


class PathTest(unittest.TestCase):
    def test_motion(self):
        for d in range(1, 36):
            start = 1 << (d*d)
            self.assertEqual(site(start-1), site(start))
            self.assertEqual(site(start), start-d)
            self.assertEqual(site(start+1), start-d+1)
            self.assertTrue(logged(start+1))
            self.assertTrue(logged(start+1+(1 << (d*d-1))))
            if d >= 2:
                self.assertFalse(logged(start+4))
                self.assertFalse(logged(start+1+(1 << (d*d))))
        self.assertEqual(sum(map(logged, range(1 << 16))), sum(d*d+1 for d in range(4)))

    def test_no_reads(self):
        words = ["".join(w) for i in range(3) for w in itertools.product("01", repeat=i)]
        for pair in itertools.product(words, repeat=2):
            program = Program(pair)
            for w in words:
                tape = w
                for r in dry(program, w, 19):
                    self.assertEqual(r.elapsed, (body(tape)+1) << (3*r.n))
                    self.assertEqual((r.empty, r.bit), (not tape, tape.startswith("1")))
                    tape = tape[1:]+(pair[r.n % 2] if tape.startswith("1") else "")


    def test_both_exposures(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/"penta_taps"
            compile_runner(path)
            _, raw = gather(path, 5)
        for digit in range(5):
            for payload in ("", "1", "3", "411"):
                images = list(verify(raw, payload, digit, 5))
                self.assertEqual(len(images), 6)
                self.assertTrue(all(i.chosen > i.head for i in images))
                self.assertTrue(all(x.level < y.level for x, y in zip(images, images[1:])))
        low, high = (list(verify(raw, p, 4, 5))[-1] for p in ("3", "0"))
        self.assertEqual((low.bit, high.bit), (False, True))
        self.assertEqual((low.level, low.shift), (high.level, high.shift))
        self.assertEqual(high.chosen-low.chosen, high.period//2)


if __name__ == "__main__":
    unittest.main()
