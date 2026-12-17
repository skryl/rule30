import unittest

from research.double_relay_bobbin_track.meet import double_relay_bobbin_track_meet as meet
from research.general.orbits.orbits import sample
from research.track.beacon.track_beacon import walk
from research.watch_head_canal.solo.watch_head_canal_solo import install


class MeetingTests(unittest.TestCase):
    def test_waiting_wall(self):
        for k in range(1, 6):
            p = meet.schedule("1", ("1",), k)
            c = meet.mount(p)
            # Compare against a separate offline full inverse. The installer
            # itself stops at the two boundary pins of the preceding tick.
            z = int(c.row.data[c.port-c.gate:][::-1], 2)
            self.assertEqual(c.row.data, install(z, c.gate).data)

    def test_exact_upper_ray(self):
        c = meet.mount(meet.schedule("1", ("000001", ""), 6))
        self.assertEqual(c.bias, 0)
        t = c.opening
        windows = [(s, c.site-t+s, c.plan.rank+1) for s in range(t+1)]
        _, data = sample(c.row, windows, "python")
        x = walk(3, c.plan.start-1)
        for raw in data:
            self.assertEqual(raw, meet.bits(x, c.plan.rank+1)[::-1])
            x = walk(x, 1)

    @unittest.skipUnless(meet.EXE.is_file(), "make orbit_fast")
    def test_all_residues(self):
        seen = set()
        for k in range(1, 5):
            for b in "01":
                p = meet.schedule("0"*k+b, ("",), k)
                seen.add((p.rank-1) % 4)
                for pol in (0, 1):
                    c = meet.mount(p, polarity=pol)
                    a = meet.replay(c)
                    self.assertEqual(a.head, int(b))
                    self.assertEqual(a.first is not None, int(b) == pol)
                    self.assertEqual(meet.replay(c, edits=[(0, 0)]).first is None,
                                     a.first is not None)
        self.assertEqual(seen, set(range(4)))

    @unittest.skipUnless(meet.EXE.is_file(), "make orbit_fast")
    def test_generated_appointment(self):
        c = meet.mount(meet.schedule("1", ("000001", ""), 6))
        a = meet.replay(c)
        self.assertEqual(a.at, (380, 17024))
        self.assertEqual(a.contact, "1"+"0"*15+"11")
        self.assertEqual(a.meeting, (388, 17030, "1001"))
        self.assertEqual(a.launch, (390, 17032, "000"))
        self.assertEqual(a.first, 58358)
        self.assertEqual(a.trip, "111")
        head = meet.replay(c, edits=[(0, 0)])
        trigger = meet.replay(c, edits=[(3, 1)])
        late = meet.replay(c, merged=True)
        self.assertEqual((head.first, trigger.first, late.first), (None, None, None))
        self.assertEqual(trigger.flips, ((386, 17034),))
        self.assertEqual(late.flips, ((388, 17032),))
        self.assertEqual(head.launch, late.launch)
        again = meet.replay(c, edits=[(1, 0), (3, 1)])
        self.assertEqual((again.first, again.trip), (a.first, a.trip))

    @unittest.skipUnless(meet.EXE.is_file(), "make orbit_fast")
    def test_retry(self):
        p = meet.schedule("1", ("01", ""), 2, loss=lambda k: int(k == 1), n=1)
        c = meet.mount(p)
        self.assertEqual(meet.replay(c, backend="scalar").head, 1)

    def test_errors(self):
        with self.assertRaises(ValueError):
            meet.mount(meet.schedule("1", ("1",), 0))
        c = meet.mount(meet.schedule("1", ("1",), 2))
        for edits in [[(2, 1)], [(0, 1)]]:
            with self.assertRaises(ValueError):
                meet.replay(c, edits=edits)
        with self.assertRaises(ValueError):
            meet.replay(c, merged=True)


if __name__ == "__main__":
    unittest.main()
