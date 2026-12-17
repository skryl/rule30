from itertools import product
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.compass_queue.overview.compass_queue import body
from research.track_chime.cone.track_chime_cone import compile_runner
from research.track_chime.drum.track_chime_drum import Device, replay


class DrumTest(unittest.TestCase):
    def test_relative_schedule(self):
        for n in range(7):
            for bits in product("01", repeat=n):
                word = "".join(bits)
                d, arm = Device.boot(13, word)
                self.assertEqual((d.q, d.u), (13 << n, 13 << (4*n)))
                self.assertEqual(arm, (76+body(word)//2)*d.q)
                for rule in ("", "0", "1", "1100", "1010101"):
                    b = word[:1] or "E"
                    t = word[1:]+(rule if b == "1" else "")
                    for copy in (0, 1, 51, 127):
                        v, cost = d.resume(b, rule, copy)
                        self.assertEqual((v.q, v.u), (8*d.q, 8*d.q*8**len(t)))
                        self.assertEqual(arm+d.sample(copy)+4*d.q+cost,
                                         (76+body(t)//2)*v.q)

    @unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
    def test_last_copy(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"drum"
            compile_runner(path)
            _, records = replay(path, (127, 0))
            self.assertEqual(["".join(r.symbol for r in word) for word in records],
                             ["10", "11", "0E", "0E"])
            for first, second in records:
                self.assertEqual(first.sample-first.start, 522*2097152)
                self.assertLess(first.sample+4*2097152, second.start)
            self.assertEqual(records[0][1].start, 1308622848)
