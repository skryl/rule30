import unittest
from itertools import product

from research.forward_loom.seam.forward_loom_seam import packed, replay as pulses, step
from research.forward_loom.seam_reader.forward_loom_seam_reader import decode, replay


class TestSeamReader(unittest.TestCase):
    def test_all(self):
        for n in range(6):
            for t in product("01", repeat=n):
                w = "".join(t)
                original = replay(w)
                final = original[-1].data
                for j in range(min(n, len(final.history)+1)):
                    changed = w[:j]+str(1-int(w[j]))+w[j+1:]
                    self.assertEqual(replay(w, edit=j), original[:j+1]+replay(changed)[j+1:])

    def test_more_than_a_hundred_cycles(self):
        w = "01100111"
        for a in replay(w, 105):
            if a.data.live:
                self.assertEqual(a.data.history, w+"1")
                self.assertEqual(a.data.tape, "0001"*6)
            else:
                self.assertEqual(a.data.history+a.data.unread, w)

    def test_only_spacing_twenty(self):
        w = "01100111"
        m = len(w)+5
        t = 20*len(w)
        origin = 20*m+26
        x = packed(w, -origin-t, origin+t)
        for _ in range(t):
            x = step(x)
        row = (x >> t) & ((1 << (origin+20*m+8))-1)
        expected = decode(row, m)
        self.assertEqual(expected.history, w)
        # Keep the endpoint, phase, and two measured sites per slot.
        # Change every other eastern site below the endpoint.
        for i in range(1, t+7):
            if i != 2 and (t-i) % 20 not in (4, 6):
                row ^= 1 << (origin+i)
        self.assertEqual(decode(row, m), expected)

    def test_delayed(self):
        for k, d, l in [(0, 0, 0), (2, 2, 1), (0, 5, 0)]:
            w = "0"+"1"*k+"0"*(2*d+1)+"1"*(l+1)
            h = pulses(w)
            self.assertEqual(h.first_mark, 8*k+12*d+4*l+21)
            self.assertEqual(h.first_alarm, 20*k+40*d+60)
            unedited = replay(w)
            for j in range(d+1):
                i = k+1+2*j
                changed = replay(w, edit=i)
                a = unedited[i+1].data
                b = changed[i+1].data
                self.assertEqual(a.unread, b.unread)
                self.assertEqual(b.tape, a.tape+"0001")
                self.assertEqual((a.phase, b.phase), (0, 2))
                self.assertEqual(changed[-1].data.tape, "0001"*(k+l+3))
                self.assertEqual(pulses(w, edit=i).first_miss, None)


if __name__ == "__main__":
    unittest.main()
