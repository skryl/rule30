from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head.rearm.watch_head_rearm import (
    ACTIVE, ALARM, HEAD, IDLE, ROUNDS, check, charge, install, replay, states, wall,
)
from research.watch_head.siren.watch_head_siren import LEFT
from research.watch.program.watch_program import STABLE, plan


class Rearm(TestCase):
    def test_both_return(self):
        self.assertEqual(ALARM, "00101010111")
        self.assertEqual(IDLE, 0xEFBBE)
        self.assertEqual(ACTIVE, sum(c << k for k, c in enumerate(plan((3, 3, 7, 3)))))
        self.assertEqual(HEAD, 55)
        for active in (False, True):
            self.assertEqual(states(active)[0], STABLE)
            self.assertTrue(all(states(active)))

    def test_placement(self):
        for n in (None, 0, 1, 4, ROUNDS):
            z = 0x7A92A91B
            row = install(z, n)
            width = 1524 if n is None else 310*n
            self.assertEqual((row.start, row.left, row.right), (1-width, LEFT, "0"))
            self.assertEqual(len(wall(n)), width)
            self.assertEqual(sum(row[i+1] << i for i in range(9)), 164)
            self.assertEqual(sum(row[i+10] << i for i in range(35)), z)

    def test_arbitrary_continuations(self):
        for z in (0, 2, 31, (1 << 640)-1, 0x12345678 << 731):
            for n in (None, 0, 1, 17):
                _, r = check(z, n, 800, backend="python")
                self.assertTrue(all(t % 20 == 16 and (n is None or t < 20*n)
                                    for t in r.alarms))
        x = install(2)
        for suffix in ("1", "001", "01100101"):
            row = Row(x.data, x.start, x.left, suffix)
            _, seen = sample(row, [(t, 0, 14) for t in range(901)], "python")
            for t, y in enumerate(seen):
                self.assertIn(int(y[1:][::-1], 2), states(True)[t % 20])
                self.assertEqual(y[:11] == ALARM, t % 20 == 16 and y[9] == "1")
                if not t % 20:
                    self.assertEqual(int(y[1:10][::-1], 2), 164)

    def test_cut_preserves_earlier_hits(self):
        z = charge("1")
        self.assertEqual(check(z, None, backend="python")[1].alarms, (976, 1536))
        for n in (1, 48, 49, 50, 77):
            record = check(z, n, backend="python")[1]
            self.assertEqual(record.alarms, tuple(t for t in (976, 1536) if t < 20*n))

    def test_queue_and_sender(self):
        for w, expected in (("", ()), ("0", ()), ("1", (976,))):
            _, tested = replay(w, backend="python")
            self.assertEqual(tested.alarms, expected)
            self.assertGreater(tested.rejected_highs, 500)
        self.assertEqual(replay("1", edited=True, backend="python")[1].alarms, ())
        self.assertEqual(replay("0", None, backend="python")[1].alarms, (1296,))
        self.assertEqual(replay("1", None, True, "python")[1].alarms, (1276,))

    @skipUnless(EXE.is_file(), "native replay")
    def test_independent_replays(self):
        for n in (None, ROUNDS):
            for w, edit in (("", False), ("0", False), ("1", False), ("1", True)):
                expected = replay(w, n, edit, "python")[1]
                self.assertEqual(replay(w, n, edit, "scalar")[1], expected)
                self.assertEqual(replay(w, n, edit)[1], expected)
