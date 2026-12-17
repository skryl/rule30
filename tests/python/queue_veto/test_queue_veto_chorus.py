import os
import unittest

from research.queue_veto.chorus.queue_veto_chorus import LAG, assemble, deadline, panel, replay, tape


class ChorusTests(unittest.TestCase):
    def test_one_public_panel(self):
        western = panel(27)
        for t in (1, 27):
            for z in (0, 1):
                x = assemble(z, 27, t)
                self.assertEqual(x.start+len(western), 281-deadline(27))
                self.assertTrue(x.data.startswith(western))

    def test_moving_contact(self):
        self.assertEqual(LAG, 2100092)
        for z in (0, 1):
            for veto in (False, True):
                check = replay(z, 1, 1, diagnostic=veto)
                self.assertEqual(check[1:], (z, 3 if z ^ veto else 13, None))

    @unittest.skipUnless(os.environ.get("CHORUS_VANE_TAPES"), "two small Penta openings")
    def test_head(self):
        self.assertEqual(tape("")[1:], (0, 13, None))
        self.assertEqual(tape("1")[1:], (1, 3, None))

    @unittest.skipUnless(os.environ.get("CHORUS_VANE_FULL"), "two full Vane orbits")
    def test_trace(self):
        self.assertEqual(replay(1, 1, 1, full=True)[1:], (1, 3, True))
        self.assertEqual(replay(1, 1, 1, full=True, diagnostic=True)[1:], (1, 13, False))


if __name__ == "__main__":
    unittest.main()
