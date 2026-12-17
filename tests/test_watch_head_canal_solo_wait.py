import unittest

from research.watch_head_canal.solo_wait import watch_head_canal_solo_wait as wait


class WaitTests(unittest.TestCase):
    def test_exact_bridge(self):
        accepted = wait.table()
        self.assertEqual(len(accepted), 82)
        self.assertNotIn(wait.KEY & 127, accepted)
        self.assertIn((wait.KEY ^ 1) & 127, accepted)
        self.assertTrue(any((u ^ 64) not in accepted for u in accepted))

    def test_record_difference(self):
        self.assertEqual(wait.START ^ wait.CONTROL, 1 << 133)
        self.assertEqual(wait.START & ((1 << 92)-1), wait.SOCKET)
        for invalid in ((0, 0), (wait.BRIDGE, -1), (wait.SOCKET, 4096)):
            with self.assertRaises(ValueError):
                wait.hop(*invalid)

    @unittest.skipUnless(wait.EXE.is_file(), "make orbit_fast")
    def test_ninth_read(self):
        for backend in ("scalar", "auto"):
            for tail in ("", "01111001"*60):
                send, hold, veto = [wait.replay(case, suffix=tail, backend=backend)
                                    for case in ("send", "control", "veto")]
                self.assertEqual(send[2:], (330, 957))
                self.assertEqual(hold[2:], (407, None))
                self.assertEqual(veto[2:], (385, None))
                self.assertEqual([len(w[1]) for w in (send, hold, veto)], [9, 14, 13])
                self.assertEqual(send[1][:8], veto[1][:8])
                self.assertEqual([w[1][8][0] for w in (send, hold, veto)], ["1", "0", "0"])
                for w in (send, hold, veto):
                    self.assertTrue(all(s.startswith(wait.CODES) for s in w[1][:-1]))
                    self.assertFalse(w[1][-1].startswith(wait.CODES))

    @unittest.skipUnless(wait.EXE.is_file(), "make orbit_fast")
    def test_phase(self):
        for site in range(137, 156):
            self.assertIsNotNone(wait.replay("send", site)[3])
            self.assertIsNone(wait.replay("control", site)[3])
            self.assertIsNone(wait.replay("veto", site)[3])


if __name__ == "__main__":
    unittest.main()
