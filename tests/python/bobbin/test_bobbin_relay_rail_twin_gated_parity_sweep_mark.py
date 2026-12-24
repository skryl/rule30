"""Independent acquisition, aperture ordering and full forward tests."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep_mark as marked


class MarkTests(unittest.TestCase):
    def test_local(self):
        for mode in range(32):
            for word in range(32):
                jump, nxt = marked.guide(mode, word)
                self.assertIn(jump, (-4, 1))
                self.assertTrue(0 <= nxt < 32)
                if mode >= 27:
                    self.assertEqual((jump, nxt), (1, mode))
                if 16 <= mode < 27:
                    expect = marked.EARLY[mode-16]
                    first = next((i for i in range(5) if (expect ^ word) >> i & 1), None)
                    if first is None:
                        self.assertEqual((jump, nxt), (-4, min(26, mode+1)))
                    else:
                        self.assertEqual((jump, nxt), (1, 27+first))

    def test_lock(self):
        # Exercise marks far beyond the initially stored receiver.
        bank = marked.sweep.bank
        mask = (1 << 811)-1
        src = bank.PLATE | (int("01"*406, 2) >> 216 << 216)
        for f in (123, 126, 127, 132, 134, 160, 173, 177, 183, 192, 221, 307, 715):
            y = src ^ (1 << f)
            state = 0
            for t in range(150):
                q = 43+5*t
                step, state = marked.guide(state, y >> q & 31)
                if step == 1:
                    self.assertEqual(t, 16+(f-123)//5)
                    self.assertEqual(q+state-27, f)
                    break
                y = bank.drive(y, "0", mask)
            else:
                self.fail("no lock")

    def test_marker(self):
        bank = marked.sweep.bank
        raw = bank.demo(4, 0)
        word = marked.mark(raw, 6)
        diff = [i for i in range(-1150, -905) if raw[i] != word[i]]
        self.assertEqual(diff, [-908-135])
        with self.assertRaises(ValueError):
            marked.mark(raw, -1)

    def test_exact(self):
        meet = marked.verify(0, 0)
        self.assertEqual((meet.flag, meet.choice, meet.zero), (2, 0, False))
        zero = marked.verify(62, 1)
        self.assertEqual((zero.flag, zero.zero), (2, True))
        early = marked.verify(60, 1)
        self.assertEqual((early.flag, early.zero), (None, False))
        self.assertTrue(marked.verify(0, 0, width=5).zero)
        self.assertTrue(marked.verify(60, 1, width=0).zero)


if __name__ == "__main__":
    unittest.main()
