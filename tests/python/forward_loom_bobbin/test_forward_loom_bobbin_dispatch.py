import unittest

from research.forward_loom_bobbin.dispatch.forward_loom_bobbin_dispatch import board, ops, replay, source, start, tempo
from research.general.orbits.orbits import EXE
from research.watch_head_canal.oscillator.watch_head_canal_oscillator import release


class Dispatch(unittest.TestCase):
    def test_fixed_geometry(self):
        controls = "001000001001"
        a, b = (board(q, controls) for q in range(2))
        self.assertEqual((a.left, a.right), (b.left, b.right))
        self.assertEqual(len(a.left), 143)
        self.assertEqual([a.start+i for i, v in enumerate(a.data) if v != b.data[i]],
                         [start(4)+45])
        self.assertEqual(a[start(4)+67], 0)
        with self.assertRaises(ValueError):
            ops("01")

    def test_exact_source(self):
        r = source(0, "001000001001")
        self.assertEqual(r.length, 8723620953724441)
        self.assertEqual(r.empty, 23143013041924305)
        self.assertEqual([x.phase for x in r.reports], [1, 3, 3, 1, 3])
        self.assertIsNone(source(1, "001000001001").empty)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Dynamics(unittest.TestCase):
    def test_all_unary_steps(self):
        for q in (0, 1):
            for g in [""]+[f"{i:03b}" for i in range(8)]:
                r = replay(q, g)
                tape = source(q, g)
                self.assertEqual([x.phase for x in tape.reports],
                                 [1+2*int(b) for b in r.states])
                self.assertEqual(r.alarm is None, tape.empty is None)

    def test_every_vote_matters(self):
        controls = "001000001001"
        for q in (0, 1):
            normal = replay(q, controls)
            for i in range(4):
                edited = replay(q, controls, flip=i)
                self.assertEqual(normal.pin, 1-edited.pin)
                self.assertEqual(edited.alarm, release(tempo(4))+1 if q else None)

    def test_reset(self):
        controls = "001110001"
        a = replay(0, controls)
        b = replay(0, controls, flip=0)
        self.assertNotEqual(a.states[1], b.states[1])
        self.assertEqual(a.states[2:], b.states[2:])
        self.assertEqual(a.alarm, b.alarm)


if __name__ == "__main__":
    unittest.main()
