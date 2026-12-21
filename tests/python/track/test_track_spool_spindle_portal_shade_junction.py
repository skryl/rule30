from itertools import product
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_junction import Reading, install, replay
from research.watch_head.feed.watch_head_feed import PRELOAD


class JunctionTest(TestCase):
    def check_run(self, code, flip=None):
        _, readings, answer = replay(code, flip=flip)
        value = 0
        self.assertEqual(len(code), len(readings))
        for k, ((data, table), raw) in enumerate(zip(code, readings)):
            total = value+data.count("1")
            c = min(2, total)
            pin = int(table[c]) ^ (table.count("1") >= 2)
            value = int(table[c]) ^ (flip == k)
            self.assertEqual(raw, Reading(int(total > 0), (2, 0, 1)[c], pin, 1-value, value))
        self.assertEqual(answer, value)
        return readings

    def test_all_tables(self):
        self.check_run([])
        for table in product("01", repeat=3):
            for bits in ("", "1", "11", "111"):
                with self.subTest(bits=bits, table=table):
                    self.check_run([(bits, "".join(table))])

    def test_fresh_records(self):
        code = [("0", "101"), ("00", "001")]
        row, stages = install(code)
        self.assertEqual((row.left, row.right, row.start), ("0", "0", 1-stages[-1].stop))
        for i, (w, f) in enumerate(code):
            for k in range(len(w)):
                updated = code.copy()
                updated[i] = (w[:k]+"1"+w[k+1:], f)
                new, times = install(updated)
                self.assertEqual(stages, times)
                start = stages[i].ray+713*k
                changes = {-row.start-j for j, (x, y) in enumerate(zip(row.data, new.data))
                           if x != y}
                self.assertTrue(changes)
                self.assertTrue(all(start <= d < start+713 for d in changes))

    def test_live_input(self):
        code = [("11", "001"), ("10", "001")]
        base = self.check_run(code)
        edited = self.check_run(code, 0)
        self.assertEqual((base[0].pin, edited[0].pin), (1, 1))
        self.assertEqual((base[1].trit, edited[1].trit), (1, 0))
        self.assertEqual((base[1].carry, edited[1].carry), (1, 0))
        for u, v in (("10", "10"), ("11", "00"), ("10", "11")):
            self.check_run([(u, "001"), (v, "001")])

    @skipUnless(EXE.is_file() and PRELOAD.is_file(), "large replay uses orbit_fast and preload_fast")
    def test_three_live_stages(self):
        code = [("1", "011"), ("1", "110"), ("0", "100")]
        self.check_run(code)
        for k in range(3):
            trial = self.check_run(code, k)
            self.assertEqual(trial[-1].carry, 0)
