import re
import unittest
from itertools import product

from research import REPO_ROOT
from research.penta_toll_swift.wake_third.penta_toll_swift_wake_third import (
    BASE, D, J, PORTS, WORD, certificate, direct, replay, signal, strip,
)


class WakeThirdTests(unittest.TestCase):
    def test_certificate(self):
        folder = REPO_ROOT / "Rule30"
        proof = (folder / "PentaTollSwiftWakeThirdCertificate.lean").read_text()
        columns = re.findall(r"^def (?:high|low) := (0x[0-9a-f]+)$", proof, re.MULTILINE)
        self.assertEqual(certificate(), tuple(int(item, 16) for item in columns))

    def test_eight_states(self):
        for n, b, c, e in product((0, 10**18), range(2), range(2), range(2)):
            r = replay(n, b, c, e)
            q = b+2*c+4*e
            self.assertEqual(r.states, ''.join(str((q-i) % 8) for i in range(8)))
            self.assertEqual(r.flags, ''.join(str(int(q == i)) for i in range(8)))
            self.assertEqual(r.borrows, ''.join(str(int((q-i) % 4 == 0)) for i in range(8)))
            self.assertEqual(r.first, BASE+40*n+5*q)
            self.assertEqual(r.edit, ())

    def test_single_borrow(self):
        for n, b, c, e in product((0, 37), range(2), range(2), range(2)):
            raw = replay(n, b, c, e)
            changed = replay(n, b, c, e, change=True)
            t, i = changed.edit
            self.assertEqual(t+i, D+40*n+J-2)
            self.assertEqual(changed.first-raw.first, 20 if not e else -20)
            self.assertEqual(changed.marked, raw.marked)
            self.assertEqual(raw.flags[4:]+raw.flags[:4], changed.flags)
            self.assertEqual(raw.states[4:]+raw.states[:4], changed.states)

    def test_reset(self):
        for e, tail in product(range(2), (0, 1, 2, 4, 7, (1 << 38)-1, 0x24b3c57)):
            x = strip(e, initial=tail)
            y = strip(e, change=True, initial=tail)
            s = 42+20*(1-e)
            self.assertEqual(x[:s], y[:s])
            self.assertEqual(x[s] ^ y[s], 1)
            self.assertEqual(y[s] & 1, 0)
            self.assertTrue(all(y[t] & 2 for t in range(s+1, s+7)))
            for t in range(s+7, len(x)):
                self.assertEqual((x[t] ^ y[t]) & 7, 4)
            for t in range(s+29, len(x)):
                self.assertEqual((x[t] ^ y[t]) & 31, 20)

    def test_detector(self):
        for i in PORTS:
            plate = list("0"*100)
            plate[i+76:i+99] = WORD
            self.assertFalse(signal(''.join(plate)))
            plate[i+140] = "1"
            self.assertTrue(signal(''.join(plate)))
            for j in range(i+76, i+99):
                saved = plate[j]
                plate[j] = str(1-int(saved))
                self.assertFalse(signal(''.join(plate)))
                plate[j] = saved

    def test_measured_log(self):
        # This is a parser and consistency check. The C++ run is separate.
        fixture = """00 0 17690097 17690117 16847632 07654321 10001000 10000000
10 0 17690102 17690122 16847637 10765432 01000100 01000000
01 0 17690107 17690127 16847642 21076543 00100010 00100000
11 1 17690132 17690112 16847627 76543210 00010001 00000001"""
        self.assertEqual(direct(fixture), {(b, c): b & c for b, c in product(range(2), repeat=2)})
        with self.assertRaises(RuntimeError):
            direct(fixture.replace("17690112", "17690111"))
        with self.assertRaises(ValueError):
            direct(fixture.splitlines()[0])

    def test_invalid(self):
        for args in ((-1, 0, 0, 0), (0, 2, 0, 1), (0, 1, 2, 1), (0, 1, 1, 2)):
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == "__main__":
    unittest.main()
