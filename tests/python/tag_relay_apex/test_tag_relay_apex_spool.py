import itertools
import os
import unittest

from research.tag_relay_apex.spool import tag_relay_apex_spool as spool


class SpoolTests(unittest.TestCase):
    def test_raw_slots(self):
        self.assertEqual(sum(map(len, spool.WORDS)), 32)
        self.assertEqual(len(spool.CODES), 16)
        for n, labels in enumerate(spool.WORDS):
            self.assertEqual(len(set(spool.DATA[n])), 7)
            self.assertEqual(spool.DATA[n][0]-3576, -476)
            for w, i in labels.items():
                for east in ("0", "1101"):
                    self.assertEqual(spool.observe(n, i, right=east), (len(w), w.ljust(7, "0")))

    def test_live_crossing(self):
        pin = spool.pin
        for n, labels in enumerate(spool.WORDS):
            self.assertEqual(labels[""], 5)
            code = "".join(pin.compile(spool.COMMANDS[n]))
            for w, i in labels.items():
                sent = pin.MESSAGES[i] & 1
                self.assertEqual(sent, int((w or "1")[0]))
                for u in (0, 1):
                    if n in (1, 2) and u > sent:
                        continue
                    raw = pin.ARRIVE[u][i]
                    target = spool.WORDS[(n+1) % 4][spool.pop(w, n, str(u))]
                    self.assertEqual(spool.LAND[n][raw], target)
                    self.assertEqual(pin.LIFT[pin.switch.act(code, raw)], target)

    def test_two_delays(self):
        for controls in itertools.product("01", repeat=5):
            w = "010"
            seen = []
            for n in range(25):
                self.assertIn(w, spool.WORDS[n % 4])
                seen.append(w[0])
                u = controls[n//4] if n % 4 == 0 and n < 20 else w[0]
                w = spool.pop(w, n, u)
            for k, value in enumerate(controls):
                self.assertNotEqual(value, seen[4*k+5])
                self.assertEqual(seen[4*k+5], seen[4*k+8])

    def test_one_erasure(self):
        for k in range(10):
            w = "010"
            for n in range(16*k+14):
                if n % 16 == 0:
                    self.assertEqual(w, "010")
                if n == 16*k+13:
                    self.assertEqual(w, "")
                    break
                self.assertTrue(w)
                w = spool.pop(w, n, "0" if n == 16*k+5 else w[0])

    @unittest.skipUnless(os.environ.get("APEX_SPOOL_FULL"), "two six-visit physical cones")
    def test_physical(self):
        for edits in ((), (5,)):
            result = spool.replay("010", 6, flips=edits, future="1101001")
            self.assertEqual(result.ticks, 3251754)
            self.assertEqual(result.sent, "010011")
            self.assertEqual(result.delivered, "010010" if edits else "010011")
            self.assertEqual(result.tape, ("010", "10", "00110", "0110", "110",
                                           "1001", "001" if edits else "0010110"))


if __name__ == "__main__":
    unittest.main()
