from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence_reef.double_relay_bobbin_track_solo_fence_reef import STOCK
from research.double_relay_bobbin_track.solo_fence_reef_duo.double_relay_bobbin_track_solo_fence_reef_duo import (
    CTS, SEND, bank, encode, listen, replay, source,
)


class DuoTests(TestCase):
    def test_two_independent_pins(self):
        b = bank(("00",) * 3)
        for i in range(3):
            for z, off in (("01", 13), ("10", 9)):
                p = bank(("00",) * i + (z,) + ("00",) * (2 - i))
                diff = [s for s in range(-30, 1300) if b.row[s] != p.row[s]]
                self.assertEqual(diff, [b.origin(i) + off])
        for s in range(-30, 1300):
            if not any(0 <= s - b.origin(j) < 15 for j in range(3)):
                self.assertEqual(b.row[s], int(STOCK[s % 15]))

    def test_all_registers(self):
        for a in product(("00", "01", "10", "11"), repeat=2):
            b = bank(a)
            r = replay(b, backend="python")
            self.assertEqual(r.commands, tuple(SEND[w] for w in b.words))
            self.assertEqual(r.reported, b.words)
            self.assertEqual(r.writes, b.words)

    def test_variable_mass_and_rank(self):
        for words in product(SEND, repeat=3):
            b = encode(words)
            result = replay(b)
            seed, written = source(words)
            self.assertEqual(seed, "".join(result.commands))
            self.assertEqual(written, "".join(result.writes))
            self.assertEqual(written, "".join(bit for _, bit in result.receipts))
            states = list(CTS.states(seed, 9 + len(written)))
            for i, w in enumerate(words):
                k = 9 + i + sum(x != "0" for x in words[:i])
                self.assertEqual(3 * i + len(states[3 * i][1]), k)
                self.assertEqual(states[k][1][:len(w)], w)
                self.assertEqual(tuple(listen(result.columns[i])),
                                 tuple((b.arrival(i) + 20 + 2*j, v) for j, v in enumerate(w)))

    def test_early_edit_then_gated_write(self):
        b = encode(("0", "11", "10", "0"))
        r = replay(b)
        self.assertEqual(r.receipts, ((266, "0"), (326, "1"), (328, "1"),
                                      (386, "1"), (388, "0"), (446, "0")))
        for i in (1, 2):
            for offset, stage in enumerate(("head", "length", "payload")):
                a = replay(b, edit=(i, stage))
                expected = {1: "10", 2: "11"}[i] if stage != "length" else "0"
                self.assertEqual(a.reported[i], expected)
                self.assertEqual(a.commands[i], SEND[expected] if stage == "head" else r.commands[i])
                self.assertEqual(len(a.receipts), 6 - int(stage == "length"))
                if i == 1:
                    self.assertEqual(a.control, ((72, 818), (90, 804), (102, 802))[offset])
                for j in range(b.n):
                    if j != i:
                        k = b.arrival(j) + 23
                        self.assertEqual(a.columns[j][:k], r.columns[j][:k])

    def test_one_shot(self):
        self.assertEqual(tuple(listen("10" * 20)), ())
        self.assertEqual(tuple(listen("00" + "1" * 19 + "0" + "1" * 30)), ((21, "0"),))
        self.assertEqual(tuple(listen("00" + "1" * 20 + "0" * 30)), ((21, "1"), (23, "0")))
        self.assertEqual(len(replay(encode(("10", "0", "11") * 3)).receipts), 15)

    def test_validation(self):
        for invalid in ((), ("00",), ("",), ("01",)):
            with self.assertRaises(ValueError):
                encode(invalid)
        with self.assertRaises(ValueError):
            bank(("0",))
        for invalid in ((2, "length"), (0, "head"), (1, "extra")):
            with self.assertRaises(ValueError):
                replay(encode(("0", "10")), edit=invalid)
