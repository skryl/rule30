from unittest import TestCase

from research.queue_veto.contact.queue_veto_contact import ACTIVE, QUIET, NORMAL, replay


class QueueVetoContact(TestCase):
    def test_all_phases(self):
        forced = {0: "00110", 3: "00001", 5: "00100", 10: "01010", 11: "00001"}
        self.assertTrue(NORMAL.isdisjoint(forced.values()))
        for p, w in forced.items():
            for seed in range(1, 32, 2):
                _, r = replay(seed, p, 4, backend="python")
                self.assertEqual(r.column, w)
                self.assertEqual((r.first, r.alarm), (0, 4))

    def test_delayed_contact(self):
        self.assertEqual(ACTIVE ^ QUIET, 1 << 5)
        for tail in ("0", "1", "00101"):
            _, r = replay(ACTIVE, tail=tail)
            self.assertEqual((r.first, r.alarm, r.pair, r.triple), (39, 40, 53, 40))
            self.assertEqual(r, replay(ACTIVE, tail=tail, backend="python")[1])
            for seed, edit, lock in ((QUIET, None, 0), (ACTIVE, 39, 41)):
                _, quiet = replay(seed, tail=tail, edit=edit)
                self.assertEqual(quiet.lock, lock)
                self.assertEqual((quiet.first, quiet.alarm, quiet.pair, quiet.triple),
                                 (None, None, None, None))
