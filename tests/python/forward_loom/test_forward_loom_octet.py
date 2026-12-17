import re
import unittest
from pathlib import Path

from research.forward_loom.octet.forward_loom_octet import board, decode, dictionary, replay, tables


def differences(bits):
    return "".join(str(int(a != b)) for a, b in zip(bits, bits[1:]))


def all_bytes():
    # Greedily extend the all-zero start to a binary de Bruijn cycle.
    seq = "0"*8
    words = {seq}
    while True:
        for bit in "10":
            w = seq[-7:]+bit
            if w not in words:
                words.add(w)
                seq += bit
                break
        else:
            return seq


class OctetTests(unittest.TestCase):
    def test_kernel_data(self):
        root = Path(__file__).resolve().parents[3]
        source = (root/"Rule30"/"ForwardLoomOctetWords.lean").read_text()
        self.assertEqual(len(dictionary()), 488)
        for label, expected in tables().items():
            number = re.search(r"def "+label+r" := (0x[0-9a-f]+)", source)[1]
            self.assertEqual(int(number, 16), expected)

    def test_all_bytes_without_edits(self):
        # A separate initial pin keeps the displayed bytes entirely generated.
        pins = "1"+all_bytes()
        a = replay(1, differences(pins))
        self.assertEqual(a.pins, pins)
        self.assertEqual(set(a.stored[8:]), {f"{i:08b}" for i in range(256)})
        self.assertEqual(a.same_site, pins[:-3])
        self.assertEqual(a.nearby, pins[:-4])
        self.assertEqual(tuple(map(decode, a.packets)), a.stored)

    def test_late_intervention(self):
        masks = "101111010000101001001101"
        normal = replay(1, masks)
        k = 11
        changed = replay(1, masks, flip=k)
        self.assertEqual(normal.stored[:k+1], changed.stored[:k+1])
        self.assertEqual(changed.pins[:k], normal.pins[:k])
        self.assertEqual(changed.pins[k:], "".join(str(1-int(b)) for b in normal.pins[k:]))
        self.assertNotEqual(normal.same_site[k], changed.same_site[k])
        for j in range(1, 8):
            self.assertEqual(normal.stored[k+j][:7-j], changed.stored[k+j][:7-j])

    def test_same_west(self):
        masks = "1101101011111001010"
        a, b = board(0, masks), board(1, masks)
        self.assertEqual(a.start, b.start)
        self.assertEqual([a.start+i for i, v in enumerate(zip(a.data, b.data))
                          if v[0] != v[1]], [0])
        x = replay(0, masks, right="00101")
        y = replay(1, masks, right="11001")
        self.assertEqual(replay(0, masks, backend="python").packets, x.packets)
        self.assertTrue(all(s != t for s, t in zip(x.pins, y.pins)))

    def test_errors(self):
        with self.assertRaises(ValueError):
            board(2, "")
        with self.assertRaises(ValueError):
            board(0, "012")
        with self.assertRaises(ValueError):
            replay(0, "011", flip=3)
        self.assertEqual(replay(0, "").stored, ("00000000",))


if __name__ == "__main__":
    unittest.main()
