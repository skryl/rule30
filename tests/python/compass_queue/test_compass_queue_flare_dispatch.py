import unittest
from itertools import product

from research.compass_queue.flare_dispatch.compass_queue_flare_dispatch import (
    PROGRAM, commands, schedule, tape, verify, verify_ray,
)
from research.quick_stop.binary.quick_stop_binary import age


class DispatchTests(unittest.TestCase):
    def test_slots(self):
        for n in range(6):
            for bits in product("01", repeat=n):
                u = "".join(bits)
                s = schedule(u)
                yes = list(commands(u, "1"))
                no = list(commands(u, "10", 48))
                self.assertEqual(s.step, 2*n+2)
                self.assertEqual(s.prior_writes, u.count("1")+1)
                self.assertEqual(s.rank, s.step+len(s.result))
                self.assertEqual(age(0, tape(u, "10"))-age(0, tape(u, "1")), 1 << s.step)
                self.assertEqual(yes[s.writer][1:], (1, "10"*s.prior_writes))
                self.assertEqual(yes[-1], (s.due, 0, s.result))
                self.assertTrue(no[s.step][0] < s.due < no[s.step+1][0])
                self.assertEqual(no[s.step][1:], (0, "10"*s.prior_writes))
                self.assertEqual(no[s.step+1][1:], (1, "0"+"10"*s.prior_writes))
                self.assertTrue(all(t % 22 == 0 for t, _, _ in yes+no))
                for path, stops in ((yes, True), (no, False)):
                    emitted = [PROGRAM.rules[p] for _, p, w in path[:-1] if w[0] == "1"]
                    self.assertEqual(emitted.count("100"), int(stops))
                    self.assertEqual(emitted.count("10"), s.prior_writes+(0 if stops else 24))

    def test_new_digit(self):
        self.assertEqual(verify_ray(""), (0x14EE1, 0x14EE0, 0x14FC6))
        for u in ("", "0", "1", "00", "01", "10", "11"):
            hot, ref, cold = verify_ray(u)
            self.assertEqual((hot ^ ref, hot & 1, cold & 1), (1, 1, 0))
            s = schedule(u)
            v = s.result[:-1]
            self.assertEqual(age(s.step, s.result)-age(s.step, v), 1 << s.rank)

    def test_opening(self):
        s = schedule("")
        self.assertEqual((s.due, s.pin, s.first_break), (3234, 336495, 676220))
        self.assertEqual(verify("", "1", backend="python")[1:], (300881, 32397))

    def test_input(self):
        with self.assertRaises(ValueError):
            tape("", "0")
        with self.assertRaises(ValueError):
            schedule("1x")
        with self.assertRaises(ValueError):
            list(commands("0", "1", -1))
