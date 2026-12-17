import unittest
from itertools import product

from research.double_tape.rhythm.double_tape_rhythm import feedback, observe
from research.double_tape.socket.double_tape_socket import board, load, replay, taps
from research.general.orbits.orbits import EXE, sample


def differences(x, y):
    assert (x.left, x.right, x.start) == (y.left, y.right, y.start)
    assert len(x.data) == len(y.data)
    return [x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b]


class SocketTests(unittest.TestCase):
    def test_all_assignments_and_switch(self):
        self.assertEqual(taps(3, 2), (183, 182, 180, 177))
        observed = set()
        for phase in range(8):
            s = board(0, phase, 3, 2)
            t = board(0, phase+8, 3, 2)
            self.assertEqual(differences(s.row, t.row), [s.j])
            self.assertEqual(s.offset, t.offset)
            for q in s, t:
                raw = "".join(str(q.row[j]) for j in q.rays)
                self.assertEqual(load(raw, 2), q.phase)
                observed.add(raw)
                reading = observe(q.row, 1, a=q.anchor)[0]
                self.assertEqual(reading.value, q.row[q.j] ^ q.row[q.j+1])
        self.assertEqual(len(observed), 16)

    def test_pulse_inputs(self):
        s = board(1, 2, 0, 2)
        for a, b in product(range(2), repeat=2):
            y = s.program(1, a, b)
            self.assertTrue(set(differences(s.row, y.row)) <= {s.j-1, s.j})
            self.assertEqual(y.pulse(0)[2], 1-b)
            self.assertEqual(y.pulse(1)[1:], (a, b, a ^ b))
            feedback(y.row, 3, a=y.anchor)
        with self.assertRaises(ValueError):
            s.pulse(2)

    def test_full_cone_zero(self):
        for operand, up in product(range(4), range(2)):
            s = board(0, 1, 2, operand, up)
            self.assertEqual(s.span, 5523-s.anchor)
            t, a, b, out = s.pulse(0)
            _, data = sample(s.row, [(t, t+s.j-1, 4), (t+1, t+s.j, 2)], "python")
            self.assertEqual(data, [f"{a}{b}00", f"{out}{b}"])
            self.assertEqual(replay(s, backend="python")[0][2:],
                             (1, 1, (operand+(1 if up else -1)) % 4))

    @unittest.skipUnless(EXE.is_file(), "compile orbit_fast for the long direct cone")
    def test_full_cone_two_steps(self):
        s = board(1, 5, 3, 2)
        self.assertEqual(replay(s), [(0, "0110", 5, 0, 2), (1, "1100", 6, 1, 1)])
        t = board(1, 1, 0, 0).program(1, 1, 1)
        when, a, b, out = t.pulse(1)
        _, data = sample(t.row, [(when, when+t.j-1, 4), (when+1, when+t.j, 2)])
        self.assertEqual(data, [f"{a}{b}00", f"{out}{b}"])
