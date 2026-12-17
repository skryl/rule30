import itertools
import os
import unittest
from functools import lru_cache

from research.forward_loom_bobbin.fifo import forward_loom_bobbin_fifo as fifo
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin
from research.tag_relay_apex.shuttle_load import tag_relay_apex_shuttle_load as load
from research.tag_relay_apex.shuttle_load import tag_relay_apex_shuttle_uniform as uniform
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES


@lru_cache(maxsize=None)
def action(table):
    script = "".join(pin.compile(table))
    return tuple(pin.LIFT[pin.switch.act(script, i)] for i in range(16))


def trace(tables, visits, flip=None):
    i = load.WAITING
    yield i
    for j in range(visits):
        bit = (pin.MESSAGES[i] & 1) ^ (j == flip)
        i = action(tables[j % len(tables)])[pin.ARRIVE[bit][i]]
        yield i


def records(l, m, r):
    return "0"*l + "1" + "0"*m + "1" + "0"*r


class LoaderTests(unittest.TestCase):
    def test_literal(self):
        for w in (1, 2, 6, 19, 101):
            z = "0"*w
            a = load.commands(z)
            for j in range(w):
                b = load.commands(z[:j]+"1"+z[j+1:])
                self.assertEqual([k for k, (s, t) in enumerate(zip(a, b)) if s != t],
                                 [w-j-1])
            self.assertEqual(len(a), w+18)

    def test_generations_and_reuse(self):
        outputs = set()
        for l, m, r in itertools.product(range(10), repeat=3):
            u = records(l, m, r)
            a, b = (l+2) % 5, (l+m+2) % 5
            if (l+m+r) % 5 != 4 or a not in (1, 2, 4) or b not in (1, 2):
                continue
            raw = fifo.load(u)
            t, _, initial = list(fifo.generations(raw, 2))[-1]
            self.assertEqual((t, initial), (10*len(u)+1, fifo.State(0, (a, b))))
            outputs.add((a, b))
            tables = load.commands(u)
            phases = list(trace(tables, 3*len(tables)))
            for i in phases[r+1:r+m+2]:
                self.assertEqual(PHASES[i] >> 5 & 1, b == 2)
                self.assertEqual(pin.MESSAGES[i] & 1, 1)
            s = initial
            for j, i in enumerate(phases):
                self.assertEqual(i == 5, j >= len(u) and not s.ones)
                if j < len(u):
                    continue
                self.assertEqual(load.fifo_at(u, j, i), s)
                if s.ones:
                    s = fifo.pop(s)
            self.assertEqual(not s.ones, a == 4)
            plan = uniform.layout(raw)
            self.assertEqual(uniform.decode(raw), u)
            self.assertEqual(plan.tables[:-1], tables[:len(u)+10])
            final = list(trace(plan.tables, len(plan.tables)))
            self.assertEqual(final[:-1], phases[:len(u)+11])
            self.assertEqual(PHASES[final[-1]] & 3, 2 if not s.ones else 3)
            self.assertGreater(plan.start, 3)
            self.assertEqual(plan.start+plan.size, plan.station+38)
            self.assertEqual(plan.duration, pin.PERIOD*(len(u)+11))
            self.assertIn(plan.size-25*plan.duration, range(2151, 2252))
            self.assertEqual(plan.date, plan.duration+78+820*(20+plan.duration//4))
        self.assertEqual(outputs, set(itertools.product((1, 2, 4), (1, 2))))

    def test_veto(self):
        for a, b, c in itertools.product((0, 1, 4), repeat=3):
            l, m, r = 2+5*a, 2+5*b, 5*c
            u = records(l, m, r)
            p = load.commands(u)
            mark = r+1+m
            base = list(trace(p, len(p)*3))
            changed = list(trace(p, len(p)*3, mark))
            self.assertEqual(base[:mark+1], changed[:mark+1])
            self.assertEqual(base[r+1:mark+1], [9]*(m+1))
            self.assertEqual(base[len(u)], 15)
            self.assertEqual(changed[len(u)], 8)
            self.assertEqual(base.index(5), len(u)+10)
            self.assertNotIn(5, changed)
            q = uniform.layout(fifo.load(u)).tables
            self.assertEqual(list(trace(q, len(q), mark))[-1], 0)

    @unittest.skipUnless(os.environ.get("APEX_SHUTTLE_LOAD_FULL"), "two six-visit trajectories")
    def test_physical(self):
        for j, phases, pair, delivered in [
                (None, (15, 15, 15), (4, 1), "011100"),
                (3, (14, 0, 8), (1, 1), "011000")]:
            r = load.replay("001001", flip=j, future="0011010")
            self.assertEqual((r.ticks, r.phases), (3251754, (10, 9, 9, 9)+phases))
            self.assertEqual(r.states, (fifo.State(0, pair),))
            self.assertEqual((r.sent, r.delivered), ("011100", delivered))


if __name__ == "__main__":
    unittest.main()
