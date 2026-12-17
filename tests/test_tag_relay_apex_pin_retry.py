import itertools
import os
import unittest

from research.tag_relay_apex.pin_retry import tag_relay_apex_pin_retry as r


class RetryTests(unittest.TestCase):
    def test_checker_uses_all_bits(self):
        for mark in range(8):
            for bits in itertools.product(range(2), repeat=5):
                m = mark
                for s, b in enumerate(bits):
                    if s == 4:
                        self.assertEqual(m & 1, bits[:4] == (0, 1, 1, 0))
                    m = r.step(s, m, b)
                self.assertEqual(m, 2 if mark == 2 or (mark & 1 and bits[0]) else 0)

    def test_every_table(self):
        for table in r.COMMANDS:
            compiled = "".join(r.pin.compile(table))
            for m, i in enumerate(r.pin.ENCODE):
                for b in range(2):
                    code = r.pin.switch.act(compiled, r.pin.ARRIVE[b][i])
                    self.assertEqual(r.pin.LIFT[code], table[m][b])

    def test_many_losses(self):
        for initial in (0, 1):
            for erased in itertools.product((0, 1), repeat=6):
                losses = {5*(n//2)+6+n % 2 for n, chosen in enumerate(erased) if chosen}
                m = initial
                samples = []
                for i in range(25):
                    samples.append(m & 1)
                    m = r.step(i % 5, m, 0 if i in losses else samples[-1])
                changes = {k for k in losses if samples[k]}
                out = tuple(r.packets(samples, changes))
                self.assertEqual(out[0].sent, str(initial)+"000")
                self.assertEqual(out[0].decision, 0)
                for k, p in enumerate(out[1:]):
                    self.assertEqual(p.sent, "0110" if initial else "0000")
                    self.assertEqual(p.decision, initial and not any(erased[2*k:2*k+2]))

    @unittest.skipUnless(os.environ.get("APEX_RETRY_FULL"), "ten physical pin visits")
    def test_one_actual_erasure(self):
        out, checks = r.replay(2, 2, (0,))
        self.assertEqual(out.duration, 5419590)
        self.assertEqual(checks, (r.Attempt("0110", "0010", 0), r.Attempt("0110", "0110", 1)))


if __name__ == "__main__":
    unittest.main()
