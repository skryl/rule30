"""Two visits to the debit stock with a short 67-slot launch."""
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_feedback as f
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


def undo(payload, phase, ticks):
    return f.bridge._undo(payload, phase, ticks, False)


def block(payload, p, q):
    s = undo(payload, 0, 1943)
    s = undo(s, 1, 144)+f.q.pair.field(f.q.pair.RELEASE, 0)
    for c in ("0"+p+"1"+q+"+00")[::-1]:
        if c == "+":
            s = undo(s, 4, 344)+f.q.pair.field(f.q.pair.USE, 0)
        else:
            s = undo(s, 7, 573)+f.q.pair.field(route.GATE[int(c)], 0)
    s = undo(s, 5, 488)+f.q.pair.field(route.fan.FAN[1], 0)
    return undo(s, 10, 976)+f.q.counter.slot(0, 5)+f.q.counter.slot(0, 0)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class DuetSpend(TestCase):
    def test_first_return(self):
        t = 6+488*67
        for p in ("0", "1"):
            s = block(block("", p, "1"), p, "1")
            s = undo(s, 23+5*67, t)
            self.assertEqual(len(s), 14666)
            for k in (66, 67):
                src = f.q.counter.board("1"*k+"0"*(67-k))
                x = Row(s+src.data, -1-len(s), "0", src.right)
                _, raw = sample(x, [(t+1019+7333*j, t-473, 1) for j in (0, 1)])
                self.assertEqual(raw[0], "0")
                if k+int(p) >= 67:
                    self.assertEqual(raw[1], str(int(k+int(p) == 67)))


if __name__ == "__main__":
    main()
