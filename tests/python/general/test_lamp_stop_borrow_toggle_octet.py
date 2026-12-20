import unittest
from itertools import product

from research.general.lamp_stop import borrow_toggle_octet as lib
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


def next_control(key, mode, q):
    # Independent Boolean specification from the seven observed sites.
    low, mid, high = (q >> i & 1 for i in range(3))
    if key and mode:
        carry = low | mid
    elif key or mode:
        carry = low | (1-mid)
    else:
        carry = (1-low) & (1-mid)
    return (low ^ key) + 2*(mid ^ low ^ (key & mode)) + 4*(high ^ carry)


def next_acc(q, acc):
    if q == 4:
        return acc
    if q in {2, 6}:
        return (acc-1) % 4
    if q in {1, 3}:
        return acc ^ 3
    return acc ^ 2


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Octet(unittest.TestCase):
    def test_all_control_transitions(self):
        for key, mode, q, payload in product(range(2), range(2), range(8), range(2)):
            with self.subTest(key=key, mode=mode, q=q, payload=payload):
                x = lib.layout(1, q, key=key, mode=mode, payload=payload)
                _, (a, b) = lib.observe(x, 1)
                self.assertEqual(a, (144, key, mode, q, 0))
                self.assertEqual(b[:4], (12432, key ^ (1-payload), mode,
                                         next_control(key, mode, q)))

    def test_all_generated_commands(self):
        for q, acc in product(range(8), range(4)):
            x = lib.layout(2, q, acc)
            _, (a, b, c) = lib.observe(x, 2)
            self.assertEqual((x.left, x.right), ("10", "0"))
            self.assertEqual(a, (144, 1, 1, q, acc))
            self.assertEqual(b, (12432, 1, 1, (q+3) % 8, next_acc(q, acc)))
            self.assertEqual(c, (24720, 0, 1, (q+6) % 8, next_acc(b.register, b.accumulator)))

    def test_cycle_and_generated_edits(self):
        x = lib.layout(16, 2)
        _, seq = lib.observe(x, 16)
        for k, z in enumerate(seq):
            self.assertEqual(z[:4], (144+12288*k, int(k < 16), 1, (2+3*k) % 8))
            if k:
                self.assertEqual(z.accumulator, next_acc(seq[k-1].register, seq[k-1].accumulator))
            if k >= 8:
                self.assertEqual(z.accumulator, seq[k-8].accumulator ^ 2)
        for i, mask in enumerate((0, 1, 0, 2, 4, 0, 0)):
            x = lib.layout(4, 2)
            _, changed = lib.observe(x, 4, edits=[(2, i)])
            self.assertEqual(changed[:3], seq[:3])
            key, mode = int(i != 0), int(i != 2)
            q, acc = seq[2].register ^ mask, seq[2].accumulator
            if i >= 5:
                acc ^= 1 << (i-5)
            for k, z in enumerate(changed[3:], 3):
                if key and mode:
                    acc = next_acc(q, acc)
                    self.assertEqual(z.accumulator, acc)
                q = next_control(key, mode, q)
                self.assertEqual(z[1:4], (key ^ (k == 4), mode, q))

    def test_changed_generated_command(self):
        x = lib.layout(3, 2)
        _, normal = lib.observe(x, 3)
        _, edited = lib.observe(x, 3, edits=[(2, 4)])
        self.assertEqual(normal[:3], edited[:3])
        self.assertEqual(normal[2], (24720, 1, 1, 0, 1))
        self.assertEqual(normal[3], (37008, 0, 1, 3, 3))
        self.assertEqual(edited[3], (37008, 0, 1, 7, 1))

    def test_initial_contact(self):
        for key, payload in product(range(2), repeat=2):
            _, (x,) = lib.observe(lib.layout(0, 5, 3, key=key, payload=payload), 0)
            self.assertEqual(x, (144, key ^ (1-payload), 1, 5, 3))


if __name__ == "__main__":
    unittest.main()
