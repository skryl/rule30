"""Two complete Track commands and diagnostics at actual mask positions."""
from itertools import product
import unittest

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.track.spool.duo import (
    RESET, edited, enabled, example, gate, mark, records, replay,
)
from research.track.spool.quad import EAST, LEAD, TERMINAL, TILE
from research.track.spool.second import transfer


def layout(mode):
    return Layout([Row(mode, b, (2,), (3,)) for b in (False, True)]
                  + [Row("prefix", b, (2,), (3,)) for b in (False, True)])


class Duo(unittest.TestCase):
    def test_counter(self):
        for x, y in product(range(6), repeat=2):
            d = example(x, y)
            self.assertEqual(d.modes, ("localStep", "broadcast", "halt" if x == 0 else "prefix"))
            self.assertEqual(d.flags, (0, int(x == 0)))
            self.assertEqual(d.reversed, int(x != 0))
        self.assertEqual(example(0, 1).bits[0], example(1, 1).bits[0])
        self.assertNotEqual(example(0, 1).bits[1], example(1, 1).bits[1])

    def test_interpreter(self):
        for pc in (1, 61):
            a, b = example(1, 0, pc), example(1, 1, pc)
            self.assertEqual(a.bits[0], b.bits[0])
            self.assertEqual(a.flags, (0, 1))
            self.assertEqual(b.flags, (0, 0))

    def test_composed(self):
        for mode in ("prefix", "broadcast"):
            program = layout(mode)
            for letters in product((0, 1), repeat=6):
                if mode == "prefix":
                    if sum(letters) % 2 or sum(sum(letters[:i+1]) % 2 for i in range(6)) % 2:
                        continue
                elif sum(letters) > 1:
                    continue
                d = replay(program, letters)
                self.assertEqual(d.flags, (sum(letters) % 2, 0))
                self.assertEqual(d.reversed, 1)

    def test_transfer(self):
        # Shorten only neutral panels. Exhaustively scan every remaining
        # site and reapply the last layer after each individual edit.
        for mode, letters in (("broadcast", (0, 1)), ("prefix", (1, 0, 1))):
            program = layout(mode)
            symbols = mark(letters)
            panels = tuple(records(program, symbols))
            body = LEAD[0]
            width = 304*2*(program.B//2)+76
            length = len(symbols)*width
            for g in (0, 1):
                for symbol in symbols:
                    body += tuple(b for j in range(program.B//2)
                                  for b in TILE[int(j == symbol)]*2)
                    body += gate(program, g, symbol)
                body += TERMINAL if g else RESET
            mid = transfer(EAST[:5], body)[1]
            end = transfer(EAST[5:], mid)[1]
            selected = mid[8+length+6]
            self.assertEqual(selected, panels[0].first)
            start = 8+selected*(length+len(RESET))
            for j, rec in enumerate(panels[selected].slots):
                symbol, low, _ = rec
                target = start+j*width+304*(2*symbol+1)+76*low+33
                self.assertEqual(mid[target], 1)
                altered = mid[:target]+(0,)+mid[target+1:]
                changed = transfer(EAST[5:], altered)[1]
                self.assertEqual(changed[8+length+40], selected)
                self.assertEqual(changed[start+length+12], 1-end[start+length+12])
                self.assertEqual(changed[start+length+12], edited(panels, (j, low)))

    def test_products(self):
        for q, code in enumerate(("002212", "120022", "002210", "120021")):
            state = tuple(map(int, code))
            self.assertEqual(enabled(state, True), q % 2)
            self.assertEqual(enabled(state, False), q)


if __name__ == "__main__":
    unittest.main()
