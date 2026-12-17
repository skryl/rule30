import itertools
import unittest
from functools import lru_cache

from research.forward_loom_bobbin.fifo import forward_loom_bobbin_fifo as fifo
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin
from research.tag_relay_apex.shuttle_load import tag_relay_apex_shuttle_load as load
from research.tag_relay_apex.shuttle_load import tag_relay_apex_shuttle_uniform as uniform


@lru_cache(maxsize=None)
def script(table):
    return "".join(pin.compile(table))


class ChainTests(unittest.TestCase):
    def test_written_controls(self):
        for a, b, c, change, rescue in itertools.product((0, 1), repeat=5):
            l, m = (4, 0) if change else (2, 2)
            u = "0"*(l+5*a)+"1"+"0"*(m+5*b)+"1"+"0"*(5*c)
            plan = uniform.layout(fifo.load(u))
            i = load.WAITING
            pending = []
            for j, table in enumerate(plan.tables):
                bit = pin.MESSAGES[i] & 1
                if j == len(u):
                    self.assertEqual(bit, change)
                    bit = 0
                if j == len(u)+2:
                    self.assertEqual(bit, 0)
                    bit = rescue
                if len(u) <= j <= len(u)+3:
                    pending.append(load.fifo_at(u, j, i).ones)
                i = pin.LIFT[pin.switch.act(script(table), pin.ARRIVE[bit][i])]
            self.assertEqual(pending, [(1 if change else 4, 1), (1, 2, 3),
                                       (2, 3, 2), (3, 2, 1+rescue)])
            self.assertEqual(i, 0 if rescue else 2)
            self.assertEqual(plan.duration-(len(u)*pin.PERIOD+1523949), 4437600)


if __name__ == "__main__":
    unittest.main()
