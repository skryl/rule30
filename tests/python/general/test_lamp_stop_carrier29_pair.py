from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_pair as lib
from research.general.orbits.orbits import EXE


class PairTest(TestCase):
    def test_loader(self):
        for p in range(29):
            for c, width in zip(lib.ENTRY+(lib.USE, lib.RELEASE), (328, 328, 481, 199)):
                self.assertEqual(len(lib.field(c, p)), width)
        jobs = [lib.Job(0, 3), lib.Job(1, 2)]
        x = lib.board("011", jobs)
        y = lib.board("011", [lib.Job(1, 3), jobs[1]])
        self.assertEqual((x.start, x.left, len(x.right)), (-1-3*715-2*527-481*5, "0", 35))
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        changes = [-i for i in range(x.start, 19) if x[i] != y[i]]
        self.assertTrue(changes)
        self.assertTrue(all(2+3*715 <= n < 2+3*715+328 for n in changes))
        with self.assertRaises(ValueError):
            lib.observe("001", jobs, -1)
        with self.assertRaises(ValueError):
            lib.board("", [lib.Job(0, -1)])
        with self.assertRaises(ValueError):
            lib.board("", [lib.Job(2, 0)])

    def check(self, bits, jobs, flip=None):
        replay = lib.observe(bits, jobs, flip)
        self.assertEqual(replay.pins, tuple(("10", "01")[j.bit] for j in jobs))
        count = bits.count("1")
        wanted = []
        for i, job in enumerate(jobs):
            bit = job.bit ^ int(i == flip)
            wanted.append(tuple(lib.Signal(count+r*bit, bit) for r in range(job.weight+1)))
            count += job.weight*bit
        self.assertEqual(replay.contacts, tuple(wanted))
        self.assertEqual(replay.total, count)

    def test_reference(self):
        self.assertEqual(lib.observe("", [lib.Job(1, 1)], backend="python").total, 1)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_updates(self):
        self.check("101", [])
        for k in range(3):
            for a, b in product(range(2), repeat=2):
                jobs = [lib.Job(a, k), lib.Job(b, 3), lib.Job(1, 1)]
                for i in (None, 0, 1, 2):
                    with self.subTest(k=k, a=a, b=b, i=i):
                        self.check("1"*k, jobs, i)


if __name__ == "__main__":
    main()
