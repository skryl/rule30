import itertools
import os
import unittest

from research.forward_loom_bobbin.fifo import forward_loom_bobbin_fifo as fifo
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin
from research.tag_relay_apex.shuttle import tag_relay_apex_shuttle as shuttle


X, Y, W = "01000", "00100", "00001"


def seed(state):
    """A padded raw word with the requested initial scan."""
    data = ""
    for r in state.ones:
        data += "0"*((r-len(data)) % 5+5) + "1"
    return data+"0"*((state.write-len(data)) % 5+5)


class ShuttleTests(unittest.TestCase):
    def test_all_clock_pairs(self):
        seen = set()
        count = 0
        for j, table in enumerate(shuttle.COMMANDS):
            code = "".join(pin.compile(table))
            for i, k in enumerate(shuttle.CODES_BY_PHASE[j]):
                if not k:
                    continue
                count += 1
                s = shuttle.CATALOGUE[k]
                seen.add(s)
                self.assertEqual(i == 5, not s.ones)
                bit = pin.MESSAGES[i] & 1
                if shuttle.enabled(s):
                    self.assertEqual(bit, int(s.ones[0] == 1))
                for u in ((0, 1) if shuttle.enabled(s) else (bit,)):
                    desired = shuttle.step(s, j, None if u == bit else u)
                    z = pin.ARRIVE[u][i]
                    out = pin.LIFT[pin.switch.act(code, z)]
                    self.assertEqual(out, shuttle.LAND[j][z])
                    actual = shuttle.CATALOGUE[shuttle.CODES_BY_PHASE[(j+1) % 9][out]]
                    self.assertEqual(actual, desired)
        self.assertEqual((len(seen), count), (35, 92))
        self.assertEqual({s.write for s in seen}, set(range(5)))
        self.assertEqual({s.ones[0] for s in seen if s.ones}, set(range(5)))

    def test_source_prefixes(self):
        self.assertEqual(sum(bool(k) for k in shuttle.CODES_BY_PHASE[0]), 14)
        for i, k in enumerate(shuttle.CODES_BY_PHASE[0]):
            if not k:
                continue
            s = shuttle.CATALOGUE[k]
            w = seed(s)
            self.assertEqual(fifo.scan(0, w), s)
            self.assertEqual(shuttle.phase(w), i)
            for t, (_, tape) in enumerate(fifo.SOURCE.states(w, 240)):
                self.assertEqual(fifo.scan(t, tape), s)
                if tape.startswith("1"):
                    s = fifo.pop(s)

    def test_independent(self):
        for a, b in itertools.product((X, Y), repeat=2):
            for choices in itertools.product((0, 1), repeat=4):
                i = shuttle.phase(a+b)
                seen = []
                for n in range(7):
                    s = shuttle.CATALOGUE[shuttle.CODES_BY_PHASE[n][i]]
                    u = pin.MESSAGES[i] & 1
                    seen.append(u)
                    if 1 <= n <= 4:
                        u = choices[n-1]
                    i = shuttle.LAND[n][pin.ARRIVE[u][i]]
                    if 2 <= n <= 4:
                        y = shuttle.CATALOGUE[shuttle.CODES_BY_PHASE[n+1][i]]
                        self.assertEqual(y.ones, (1+choices[n-2], 1+choices[n-1]))
                self.assertEqual(seen[3:7], [1-u for u in choices])

    def test_renewal(self):
        for cycles in (0, 1, 3):
            for rescue in (False, True):
                i = shuttle.phase(X+X)
                for n in range(36*cycles+25):
                    k = n-36*cycles
                    s = shuttle.CATALOGUE[shuttle.CODES_BY_PHASE[n % 9][i]]
                    self.assertEqual(not s.ones, k >= 10 and not rescue)
                    if k >= 4 and rescue:
                        self.assertEqual(s, fifo.State(1, (2, 2)))
                    bit = pin.MESSAGES[i] & 1
                    if k == 0:
                        self.assertEqual(bit, 1)
                        bit = 0
                    if k == 2:
                        self.assertEqual((bit, s.ones), (0, (2, 3, 2)))
                        bit = int(rescue)
                    i = shuttle.LAND[n % 9][pin.ARRIVE[bit][i]]

    @unittest.skipUnless(os.environ.get("APEX_SHUTTLE_FULL"), "three four-visit trajectories")
    def test_physical(self):
        for source, changes, sent in [(W+X, (), "0100"), (W+X, (2,), "0101"),
                                      (X+X, (0, 2), "1101")]:
            r = shuttle.replay(source, 4, flips=changes, future="1011001")
            self.assertEqual((r.ticks, r.sent), (2167836, sent))
            self.assertEqual(r.delivered, "0111" if changes else "0100")
            self.assertEqual(r.states[1:3], (fifo.State(0, (1, 2, 3)), fifo.State(0, (2, 3, 2))))
            self.assertEqual(r.states[4], fifo.State(1, (2, 2 if changes else 1)))


if __name__ == "__main__":
    unittest.main()
