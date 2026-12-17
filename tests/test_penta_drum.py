"""Integer and SIMD raw checks of the uniform external wire arrangement."""
import unittest
from collections import deque

from research.general.orbits.orbits import EXE
from research.penta.cord.penta_cord import seed, wired
from research.penta.drum.penta_drum import Turn, plan, replay


def model(payload, tape, visits):
    """Explicit FIFO, independently of the visit-to-parent formulas."""
    queue = deque([(True, None)]+[(False, d) for d in tape])
    old, phase, turns = False, 0, []
    for _ in range(visits):
        marker, d = queue.popleft()
        alarm = old and marker
        old = (old or marker) and d is None
        out = [phase if d == r else None for r in range(3)]
        out.extend((phase+r) % 5 if d == 4 else None for r in payload)
        phase = (phase + (2 if d == 1 else int(d == 3))) % 5
        queue.extend((i == 0 and marker, cell) for i, cell in enumerate(out))
        slots = "".join("-" if v is None else str(v) for v in out)
        turns.append(Turn(old, marker, alarm, slots, phase))
    return turns


class DrumTest(unittest.TestCase):
    def test_cadence(self):
        for p, a in [([], []), ([4, 3], [3]), ([3], [0, 1, 2, 3, 4])]:
            visits = 19
            drum, reads = plan(p, a, visits)
            stride = 254+41*len(p)
            self.assertEqual(drum.block, visits*stride)
            n, addr = 0, [(None, None), (None, None)]
            for t, x, size, *args in drum.events:
                if size:
                    addr.extend((t, x+j) for j in range(size))
                    continue
                self.assertEqual(t, 39*n)
                self.assertEqual(x, -18*n-1)
                if args[0] >= 2:
                    self.assertLess(addr[args[0]][0], t)
                n += 1
            self.assertEqual(n, drum.block)
            for j, (_, _, alarm, children, _) in enumerate(reads):
                self.assertEqual(len(children), 3+len(p))
                block = j*stride+49
                self.assertEqual(addr[alarm[0]], (39*block+8, -18*block-1))

    def test_integer(self):
        for p, a, k in [([], [], 2), ([4], [1], 2)]:
            self.assertEqual(replay(p, a, k, "python")[1], model(p, a, k))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_deliveries(self):
        for p, a, visits in [([0], [3], 11), ([0], [1], 11), ([3], [4], 43),
                             ([2, 0], [4, 3, 2, 1, 0], 19), ([], [], 14)]:
            with self.subTest(p=p, a=a):
                _, turns = replay(p, a, visits)
                self.assertEqual(turns, model(p, a, visits))
                if a == [4]:
                    self.assertEqual([i for i, t in enumerate(turns) if t.alarm], [42])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_generated_cell_and_first_delayed_use(self):
        drum, reads = plan([0], [3], 11)
        initial = seed("", drum.block)
        events = list(drum.relative())
        target = reads[1][3][0][0][0]
        alarm = reads[-1][2][0]
        _, base = wired(initial, events)
        self.assertEqual((base[target], base[alarm]), ("0", "1"))
        # Set the actual output cell high before it is sampled.
        t, pos = 16310, -7525-16310+57*drum.block
        i = events.index((t, pos, 1))
        events.insert(i, (t, pos, 0, 1))
        _, changed = wired(initial, events)
        self.assertEqual((changed[target], changed[alarm]), ("1", "0"))
        # Retain the physical intervention, but disconnect only its first use.
        j = next(j for j, event in enumerate(events) if event[3:] == (target,))
        self.assertEqual(events[j][0], 71565)
        events[j] = (*events[j][:3], 0)
        _, isolated = wired(initial, events)
        self.assertEqual((isolated[target], isolated[alarm]), ("1", "1"))
