from unittest import TestCase
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import run, card, CORE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import count, State


class TestSpool(TestCase):
    def test_raw(self):
        self.assertEqual([row[3] for row in run(2)], ["", "0", "0010"])

    def test_erase(self):
        self.assertEqual([row[3] for row in run(2, erase=0)], ["", "", "0"])
        self.assertEqual(run(2, erase=1)[-1][3], "010")

    def test_mixed(self):
        for u in ("", "0124"):
            for v in ("", "401"):
                self.assertGreaterEqual(run(2, u, v)[-1][2], 4*(len(v)+1)-1)

    def test_shared(self):
        self.assertEqual(len(CORE), 17)
        for r in range(5):
            self.assertEqual(count(card(r)), State(1, (r,)))
