import unittest

from research.coupler.beacon.coupler_beacon import probe, sequence
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import chunks, initial
from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import EXAMPLE, State, initial as twin, rows


class BeaconTests(unittest.TestCase):
    def test_all_lanes(self):
        a = Layout((Row("prefix", True, (1,), (0, 2)), Row("broadcast", True, (2,), (1,)),
                    Row("halt", False, (), ()), Row("localStep", False, (2,), (0,))))
        p = a.literal()
        for lane, (m, off) in a.lanes.items():
            for s in a.symbols:
                if not a.ok(lane, s):
                    continue
                frame = "0"*s+p+"0"*(a.width[s]-s)
                self.assertEqual(frame[off+m*(16*a.B+1)], "0" if lane in ("stop", "rest") else "1")

    def test_generated_command(self):
        for kind, flag in (("broadcast", True), ("localStep", False), ("halt", False)):
            a = Layout((Row(kind, flag, (0,), (0,)),))
            tape = initial(a, (0,))
            result = probe(a, tape)
            v = "".join(chunks(tape, a.literal()))
            j = k = 0
            while True:
                j += 20*len(v)
                k += 1
                odd = len(v) % 2
                v = v[::2]
                if odd:
                    break
            self.assertEqual(k, result.sweep)
            # The target lies in the unread input at this command.
            x = "".join(("10000000", "01000000")[int(b)] for b in v)
            self.assertEqual(int(x[result.command-j]), result.head)
            self.assertEqual(result.contact, int(kind == "halt"))

    def test_twin(self):
        a = Layout(rows(EXAMPLE))
        tape = twin(a, State(0, 2, 0))
        ps = list(sequence(a, tape, 20))
        self.assertEqual([p.contact for p in ps], [0]*10+[1])
        self.assertEqual([p.command % 8 for p in ps], [5]*11)
        self.assertEqual(len(set(p.address for p in ps)), 3)
        self.assertEqual(ps[-1].sweep, 119)
        self.assertEqual(ps[-1].command, 1018306584075611990441567834334139575310215688968942781)

    def test_arbitrary_prefix(self):
        a = Layout(rows((("incX", 0),)))
        ps = list(sequence(a, twin(a, State(0, 100, 80)), 12))
        self.assertEqual([p.contact for p in ps], [0]*12)
        self.assertTrue(all(p.command < q.command for p, q in zip(ps, ps[1:])))
