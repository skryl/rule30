from itertools import product

import unittest

from research.forward_loom.seam.forward_loom_seam import commands, packed, remove_high, replay
from research.watch.program.watch_program import plan, WALL


class TestSeam(unittest.TestCase):
    def test_unconditional_signal_and_live(self):
        r = replay("")
        assert (r.first_mark, r.first_alarm, r.first_miss) == (5, 20, 21)
        assert replay("0", cycles=100).copies == 1
        assert replay("1").first_mark == 9

    def test_temporal_data_only(self):
        w = "011011"
        base = plan(commands(w))
        for i, b in enumerate(w):
            changed = w[:i]+str(1-int(b))+w[i+1:]
            v = plan(commands(changed))
            assert [j for j in range(len(v)) if base[j] != v[j]] == [20*i+4]
            span = 310*(len(w)+1)
            assert packed(changed, -span-154, -span) == int("".join(map(str, WALL)), 2)

    def test_small_all(self):
        for n in range(6):
            for bits in product("01", repeat=n):
                w = "".join(bits)
                r = replay(w, cycles=8)
                assert (r.first_mark is None) == (r.copies > 0)
                for i in range(min(n, len(r.slots))):
                    v = w[:i] + str(1-int(bits[i])) + w[i+1:]
                    assert replay(w, edit=i) == replay(v)

    def test_earlier_and_later_veto(self):
        for k, l in [(0, 0), (2, 1), (3, 0), (17, 2)]:
            w = "0"+"1"*k+"01"+"1"*l
            r = replay(w)
            assert r.first_alarm == 20*k+60
            assert r.first_mark == 8*k+4*l+21
            assert [s.emitted for s in r.slots] == [""] + ["0001"]*k + ["", "11"]
            assert replay(w, edit=k+1).copies == k+l+3
            assert replay(w, edit=k+2).copies == k+l+1

    def test_remove_high(self):
        for w in ("0", "01111", "00011", "0110011"):
            for k in (0, 1, 100):
                assert remove_high(w, k) == (8, 4)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("11", edit=1)
        with self.assertRaises(ValueError):
            remove_high("11", 0)
        with self.assertRaises(ValueError):
            replay("x")


if __name__ == "__main__":
    unittest.main()
