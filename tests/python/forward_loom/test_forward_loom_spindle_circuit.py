import unittest

from research.forward_loom.spindle_circuit.forward_loom_spindle_circuit import (ANCHOR, CODE, DELAY, SHIFT, STRIDE,
                                          run, slots, step)


class SpindleCircuitTests(unittest.TestCase):
    def test_shift(self):
        for i in range(8):
            p = CODE[i]
            for op in SHIFT:
                p = step(op, p)
            s = format(i, "03b")
            self.assertEqual(slots(p), s[1:]+str(int(s[:2] != "11")))

    def test_cascade(self):
        for i in range(8):
            bits = format(i, "03b")
            for loops in (0, 1, 2, 5, 17):
                phases, flips, alarms = run(bits, loops)
                self.assertFalse(flips)
                v = bits
                for j in range(loops+1):
                    self.assertEqual(slots(phases[5+49*j]), v)
                    e = str(int(v[:2] != "11"))
                    v = e+v[2]+e
                m = int(v[:2], 2)
                dates = tuple(DELAY+(7*loops+8+k)*STRIDE+ANCHOR for k in range(5+m, 8))
                self.assertEqual(alarms, dates)

    def test_edit(self):
        p, _, alarms = run("111")
        self.assertEqual(alarms[0], 1266578)
        q, flips, alarms = run("111", edit=True)
        self.assertEqual(flips, ((663563, 7),))
        self.assertEqual(p[:55], q[:55])
        self.assertFalse(alarms)


if __name__ == "__main__":
    unittest.main()
