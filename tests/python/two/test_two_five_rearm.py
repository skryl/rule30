import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two.five_rearm.two_five_rearm import Command, compile_program, launch, replay


class RearmTest(unittest.TestCase):
    def test_header_and_operands(self):
        for a in (0, 16):
            d = Command(0, 3, a)
            tape = compile_program([d], backend="python")
            self.assertEqual((len(tape), d.ticks), (5468, 5997))
            self.assertEqual(launch(tape, 0).data[:-2], launch(tape, 1).data[:-2])
            for q in (0, 1):
                obs, = replay([d], q, right="011101", backend="python")
                self.assertEqual(obs.pulses, (1-q,))
                self.assertEqual(obs.signed, ((1, q),))
                self.assertEqual((obs.opened, obs.closed), (a, (a-1+q) % 256))
                self.assertEqual(obs.borrows, tuple(not q and a % 4**i == 0 for i in range(1, 5)))
                self.assertEqual(obs.outgoing, int(q == 0 and a == 0))

    @unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
    def test_feedback(self):
        ds = (Command(0, 3, 0), Command(1, 3, 0), Command(0, 3, 0), Command(0, 3, 16))
        kwargs = dict(right="0111", target="1010001")
        a = replay(ds, 0, **kwargs)
        b = replay(ds, 1, **kwargs)
        self.assertEqual([(r.tick, r.site) for r in a],
                         [(0, 0), (5997, 529), (141274, 13986), (147271, 14515)])
        for branch in (a, b):
            for r, s in zip(branch, branch[1:]):
                self.assertEqual(s.incoming, r.outgoing)
            for d, r in zip(ds, branch):
                self.assertEqual(r.pulses, (0,)*d.count+(1-r.incoming,))
                self.assertEqual(r.signed, ((1, 1),)*d.count+((1, r.incoming),))
                self.assertEqual(r.opened, d.a)
                self.assertEqual(r.closed+1-r.incoming, d.a+256*r.outgoing)
        self.assertEqual([r.closed for r in a], [255, 0, 255, 16])
        self.assertEqual([r.closed for r in b], [0, 255, 0, 15])
        c = replay(ds, 0, flip=(a[1].tick, a[1].site), **kwargs)
        self.assertEqual(c[0], a[0])
        self.assertEqual(c[1].pulses, b[1].pulses)
        self.assertEqual(c[1].signed, b[1].signed)
        self.assertEqual(c[1].borrows, b[1].borrows)
        self.assertEqual(c[2:], b[2:])


if __name__ == "__main__":
    unittest.main()
