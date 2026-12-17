import unittest

from research.quick_stop.chime.quick_stop_chime import Result, commands, replay, validate


class ChimeTests(unittest.TestCase):
    def test_ordinary(self):
        validate("python")
        self.assertEqual(commands("01")[-1], (106, 2, "11"))
        self.assertEqual(replay(backend="python"),
                         Result("01", False, "11", "11", (), 649, 39, 692, None))
        self.assertEqual(replay("00", backend="python"),
                         Result("00", False, "01", "01", (), None, None, None, 440))

    def test_writer_and_rescue(self):
        veto = replay(writer_flip=True)
        self.assertEqual(veto.changes, ((6, 77),))
        self.assertIsNone(veto.stop)
        rescue = replay(writer_flip=True, assign="11")
        self.assertEqual(rescue.changes, ((6, 77), (106, 176)))
        self.assertEqual((rescue.warning, rescue.operand, rescue.stop), (693, 125, 736))

    def test_all_assignments(self):
        for q in ("00", "01", "10", "11"):
            cold = replay("00", assign=q)
            self.assertIsNone(cold.stop)
            self.assertEqual(cold.quiet_from, 440)
            for veto in (False, True):
                r = replay(writer_flip=veto, assign=q)
                self.assertEqual(r.stop is not None, q == "11")
                self.assertEqual(r.quiet_from is None, q == "11")
        self.assertEqual(replay(assign="01").changes, ((106, 176),))
        self.assertEqual(replay(assign="10").changes, ((106, 172),))

    def test_scope(self):
        for bad in ("", "1", "10", "11", "010"):
            with self.assertRaises(ValueError):
                replay(bad)
        with self.assertRaises(ValueError):
            replay("00", writer_flip=True)
        with self.assertRaises(ValueError):
            replay(assign="1")
