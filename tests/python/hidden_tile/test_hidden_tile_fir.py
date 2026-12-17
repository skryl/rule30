"""Exercise the Fir handoff and choices without the distant terminal plate."""

from itertools import product
import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.fir.hidden_tile_fir import HANDOFF, _send, _stage, bits, parse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for the long inverse")
class FirTests(unittest.TestCase):
    def test_handoff(self):
        cards = parse("0101100110")[4]
        low = _send("10"*30, cards)
        windows = [(HANDOFF+7*i, 1-7*i-14, 15) for i in range(3)]
        windows.append((HANDOFF+21, -20, 1))
        for a, b in product((0, 1), repeat=2):
            row = Row(low+_stage(a, b), -4850-len(low))
            edits = [()]
            if b:
                edits += [(((6, 2)[a], (72, 71)[a]),), (((790, 786)[a], 849),)]
            for changes in edits:
                with self.subTest(a=a, b=b, changes=changes):
                    state = int(b and not changes)
                    expected = []
                    for c in cards:
                        expected.append(bits(c)+str(state))
                        state = int(c[state])
                    expected.append(str(state))
                    self.assertEqual(sample(row, windows, flips=changes)[1], expected)

    def test_raw_tap(self):
        for a in (0, 1):
            changed = {i-4850 for i, (p, q) in enumerate(zip(_stage(a, 0), _stage(a, 1)))
                       if p != q}
            self.assertEqual(changed, {45+(21, 24)[a]})


if __name__ == "__main__":
    unittest.main()
