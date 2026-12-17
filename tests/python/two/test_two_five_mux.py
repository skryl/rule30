import unittest

from research.double_tape.socket import double_tape_socket as socket
from research.double_tape.rhythm.double_tape_rhythm import feeder, mount, observe, phase
from research.general.rule30.rule30 import Row
from research.two.five_mux.two_five_mux import consumer, replay, socket as connected


class MuxTest(unittest.TestCase):
    def test_feedback(self):
        samples = set()
        for code in (0, 8, 34, 96):
            x = mount(Row(f"{code:08b}"[::-1], 0), -9)
            obs = observe(x, 9, a=-9)
            k = next(i for i in range(8) if (obs[i].value, obs[i+1].value) == (0, 1))
            p = consumer(k+1)
            base = replay(p, x, -9)
            alt = replay(p, x, -9, edit=True)
            self.assertEqual([a[1] for a in base.writes], [h.value for h in obs[:k+2]])
            self.assertEqual([a[1] for a in alt.writes[-2:]], [1, 0])
            self.assertEqual(base.hits, (base.date,))
            self.assertEqual(alt.hits, ())
            self.assertEqual(alt.edit[0], 11*k+phase(base.pins[k]))
            samples.add(alt.edit[0] % 11)
        self.assertEqual(samples, {4, 5})

    def test_fresh_strobes(self):
        x = feeder(1, 2)
        n = 26
        obs = observe(x, n+1)
        p = consumer(n, [(4, 3, 2, 1, 0)])
        raw = replay(p, x, 175)
        self.assertEqual(raw.writes, tuple((1-o.value, o.value, 1-o.value) for o in obs))
        self.assertEqual(raw.states, (4*(1-obs[-1].value), 4*obs[-1].value))

    def test_signed_operand(self):
        p = consumer(1)
        x = feeder(0, 2)
        a = replay(p, x, 175)
        b = replay(p, x, 175, edit=True)
        self.assertEqual(a.states, (0,))
        self.assertEqual(b.states, (4,))
        self.assertEqual(b.edit, (5, p.data_site-1))
        self.assertEqual(a.hits, (a.date,))
        self.assertEqual(b.hits, ())

    def test_shared_counter(self):
        p = consumer(0)
        left, right = (socket.board(0, i, 1) for i in (0, 2))
        a, b = (replay(p, z.row, z.anchor) for z in (left, right))
        self.assertEqual(len(a.hits)+len(b.hits), 1)
        x, y = connected(p, left), connected(p, right)
        diff = [j+x.row.start for j, (m, n) in enumerate(zip(x.row.data, y.row.data)) if m != n]
        self.assertEqual(diff, [left.j])
        for z in (x, y):
            self.assertEqual(socket.replay(z, backend="python")[0][2:], (z.phase, 1, 3))


if __name__ == "__main__":
    unittest.main()
