from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_watch as watch
from research.general.orbits.orbits import EXE


class DuetWatch(TestCase):
    def test_operand(self):
        for n in range(15):
            bits = "01"*n
            v = watch.operand(bits)
            self.assertEqual(len(v), 406*(8*(len(bits)//7)+2))
            self.assertEqual(v.count("1"), 128*n)
            self.assertEqual(3416*(len(v)//203)+v.count("1"),
                             16*(8*watch.checkpoint(len(bits), n)+6))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file() and environ.get("RULE30_BRIDGE_WATCH"),
                "set RULE30_BRIDGE_WATCH=1 for the moving first-hit scans")
    def test_first(self):
        a, b = (watch.observe(bit, 14) for bit in "01")
        watch.check(a, "0")
        watch.check(b, "1")
        self.assertEqual((a.first, b.first), (403185, 406897))
        self.assertEqual(a.moving, b.moving)
        self.assertEqual(a.moving[-1], (403176, 0))
        self.assertEqual(a.probes[-1], watch.Entry(854, 403192, 0, 0, 1, 2, 3))
        self.assertEqual(b.probes[0], watch.Entry(854, 403192, 1, 0, 3, 2, 1))
        self.assertEqual(b.probes[1], watch.Entry(862, 406904, 0, 0, 1, 0, 1))
        z = watch.observe("0", 14, edit=True)
        watch.check(z, "0", edit=True)
        self.assertEqual(z.moving, a.moving)
        self.assertEqual(z.probes[0][4:], b.probes[0][4:])
        for bit, other in (("0", b), ("1", a)):
            altered = watch.observe(bit, 14, toggle=0)
            watch.check(altered, bit, toggle=0)
            self.assertEqual(altered.moving, a.moving)
            self.assertEqual(altered.probes, (other.probes[0],))


if __name__ == "__main__":
    main()
