from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import code, lag, load, raw, scan, send
from research.forward_loom_braid.bell110_bobbin.forward_loom_braid_bell110_bobbin import HEADER, dates, field, mirror, replay, unpack
from research.general.orbits.orbits import EXE


class BobbinReceiver(unittest.TestCase):
    def test_unframed_mirror(self):
        for m in range(8):
            x = mirror(m)
            self.assertEqual(send(*send(*scan(0, x))), (4, (4, 1, 2, 4, 1)))
            self.assertEqual(x+HEADER, (HEADER+"0"*(1+5*m))+HEADER)

    def test_self_delimiting(self):
        for n in range(6):
            for v in product("01", repeat=n):
                w = "".join(v)
                tape, d = unpack(field(w))
                self.assertEqual(tape, load(code(w)))
                self.assertEqual(d, 21+5*(n+w.count("1")))
                self.assertEqual([k for k in range(3, len(field(w)), 5)
                                  if field(w)[k] == "1"], [d+7])

    def test_symbolic_schedule(self):
        for w in ("", "0001", "0010", "1110"):
            entries = list(dates(w, 150))
            self.assertEqual(entries[1][1], 768)
            self.assertTrue(all(r[1] < s[1] for r, s in zip(entries, entries[1:])))
            self.assertEqual([r[2] for r in entries], raw(load(code(w)), len(entries)-1))
            for k, _, q in entries[lag(w)+len(w):]:
                self.assertEqual(q, raw(w, k-lag(w))[-1])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
    def test_same_gate(self):
        for w in ("", "0010"):
            r = replay(w, 2)
            self.assertEqual(r.windows, ("101101",))
            self.assertEqual(r.alarm, 11400)


if __name__ == "__main__":
    unittest.main()
