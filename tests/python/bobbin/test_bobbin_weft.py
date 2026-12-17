import unittest
from collections import deque

from research.bobbin.weft.bobbin_weft import accepted, advance, counters, enter, horizon, lanes, resume, timing
from research.copper_guard.atlas.copper_guard_atlas import program
from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import LOW, follow, seed
from research.general.rule30.rule30 import words


class WeftTests(unittest.TestCase):
    def test_all_small_tables(self):
        for n in range(3):
            for mask in range(1 << (1 << n)):
                bits = format(mask, f"0{1 << n}b")
                for x in words(n):
                    if len(x) != n:
                        continue
                    state = 0
                    for op in program(bits, x):
                        state = int(op[state])
                    self.assertEqual(state, int(bits[int(x[::-1] or "0", 2)]))
                    j, q = enter(bool(state), x)
                    self.assertEqual((j % 5, q[0]), (2, str(state)))
                    self.assertEqual(len(q), 10*n+(15 if state else 12))

    def test_echo(self):
        for w in words(6):
            self.assertEqual(accepted(w), 60*len(w)+78)

    def test_arrays(self):
        for payload in words(4):
            t = 50*len(payload)+59
            for i, (j, width, reads, returned) in enumerate(lanes(payload, 9)):
                self.assertEqual(j, t)
                self.assertEqual(width, 5*(i+2)*(1+len(payload)))
                self.assertEqual((reads, returned), ("1"+payload, "1"+payload))
                t += 3*width

    def test_shifted_continuation(self):
        for v in words(7):
            t, q = resume(v)
            k = len(v)
            w = advance(0, v, k)
            for _ in range(40):
                self.assertEqual((t % 5, q), (k % 5, w))
                if not q:
                    break
                q, w = advance(t, q, 1), advance(k, w, 1)
                t += 1
                k += 1
        # An arbitrary raw tape can die. The survivor premise matters.
        self.assertEqual(resume("0000")[1], "")

    def test_generated_mod_four(self):
        runs = list(counters("00011011", 9))
        self.assertEqual([r.pairs for r in runs[:5]],
                         ["00011011", "01101100", "10110001", "11000110", "00011011"])
        self.assertEqual(runs[-1].tick-runs[0].tick, 2*(51060*4+30630))

    def test_one_low_changes_next_high(self):
        t, v = resume(seed("01"))
        queue = deque(v)
        for r in range(8):
            i = (r+1) % 4
            j = (r+2) % 4
            other = queue.copy()
            other[LOW[i]] = str(1-int(other[LOW[i]]))
            later, normal = follow(queue, t, 1, i)
            changed, edited = follow(other, t, 1, i)
            self.assertEqual(normal.pairs[0], edited.pairs[0])
            self.assertNotEqual(normal.pairs[1], edited.pairs[1])
            self.assertEqual(later, changed)
            _, u = follow(queue.copy(), later, 1, j)
            _, z = follow(other, changed, 1, j)
            self.assertNotEqual(u.pairs[0], z.pairs[0])
            self.assertNotEqual(u.pairs[1], z.pairs[1])
            t = later

    def test_visible_budget(self):
        for r in range(17):
            for q in (0, 1, 2**80):
                t = 17*q+r
                self.assertEqual(horizon(t), 533*q+r+2265)
                self.assertLess(147*horizon(t), 533*(731+147*q-r))
        for n in (0, 1, 3, 17, 512):
            for unit in (16, 32768, 2**501):
                trigger, end, due = timing(10*n+15, unit)
                self.assertLess(trigger+72, end)
                self.assertLess(end, due)

    def test_invalid(self):
        for f, args in ((timing, (1, 0)), (horizon, (-1,)), (accepted, ("2",))):
            with self.assertRaises(ValueError):
                f(*args)
        for f, args in ((lanes, ("0", -1)), (counters, ("1", 2))):
            with self.assertRaises(ValueError):
                list(f(*args))
