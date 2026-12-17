from unittest import TestCase

from research.queue_dial.collision.queue_dial_collision import FLAG, IDLE, PROGRAM, build, replay, source


class DialCollisionTest(TestCase):
    def test_unmarked_is_live(self):
        tape = [v for _, v in PROGRAM.states(IDLE, 1024)]
        self.assertEqual(len(tape), 1025)
        self.assertEqual(tape[:4], ["0001", "001", "01", "1"])
        self.assertEqual(tape[4:], tape[:-4])
        self.assertTrue(all(FLAG not in v for v in tape))

    def test_append_and_regeneration(self):
        tape = [v for _, v in PROGRAM.states("0100", 8)]
        self.assertNotIn(FLAG, tape[1])
        self.assertEqual(tape[2], "00"+FLAG)
        self.assertEqual(tape[4], FLAG)
        self.assertEqual(tape[8], FLAG*2)
        for n in range(6):
            for b in (0, 1):
                j, early, late, v = source(n, b)
                self.assertEqual(j, (4 << (n+1))+2)
                self.assertEqual(v, "10"+FLAG*(2 << n) if b else "01")
                self.assertGreater(late, early+2)

    def test_physical_collision_and_recovery(self):
        for b in (0, 1):
            self.assertEqual(build(b)[2], (3, 2, 1, 3, 3))
            for edit in (False, True):
                _, got, crossing, short = replay(b, veto=edit)
                self.assertEqual(got, ["01001", "111", "0"] if b else ["00000", "000", "0"])
                self.assertEqual(crossing, 1503772662 if b else 7421942)
                self.assertEqual(short, (330, 331) if b ^ edit else (None, None))

    def test_invalid(self):
        for n, b in ((-1, 0), (0, 2)):
            with self.assertRaises(ValueError):
                source(n, b)
