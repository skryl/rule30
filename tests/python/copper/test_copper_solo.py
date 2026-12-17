from itertools import product
from unittest import TestCase

from research.copper.solo.copper_solo import BLOCK, events, pack, reports, update, vertical
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode


class TestSolo(TestCase):
    def test_prefix(self):
        for n in range(18):
            tape = "01"*n
            z = pack(tape)
            self.assertEqual((len(z)+1) % 3, 0)
            self.assertEqual(z.lstrip("0")[1:], tape)
            self.assertLessEqual(len(z)-len(tape), 3)

    def test_column(self):
        for slot, active, east in product(range(7), (False, True), ("0", "1")):
            _, seen = vertical(slot, active, tail=east)
            self.assertEqual(vertical(slot, active, "python", east)[1], seen)
            self.assertEqual(seen.count("1") == 1, not active)
            self.assertEqual(seen == "110", active and (BLOCK*slot % 7 >= 5))

    def test_idle_is_inert(self):
        for slot in range(7):
            for b in (False, True):
                self.assertEqual(update(b, vertical(slot, False)[1]), (b, False))

    def test_trigger(self):
        # Lead 00 guarantees a cold first complete gap.
        n = 430
        for payload in ("111", "010", "001", "1010010010"):
            program = latch(payload).program
            for width in range(5):
                for bits in product("01", repeat=width):
                    word = "00"+"".join(bits)
                    src = list(program.states(encode(word), n))
                    stream = list(events(program, word, n))
                    self.assertEqual((stream[1][2]-stream[0][2]) % 7, 1)
                    expected = [j for j in range(20, n+1) if src[j-20] == (4, "10000000")]
                    self.assertEqual([j for j, _ in reports(stream)], expected)
