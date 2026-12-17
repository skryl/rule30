import unittest

from research.general.rule30.rule30 import Program
from research.track_flag.recall.track_flag_pocket import Pocket, TRIGGERS
from research.track_flag.slate.track_flag_slate import Buffer
from research.track_flag.slate.track_flag_slate_replay import block, replay, square, window
from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_pair_read.single.track_pair_read_single import Reader as Marker


class PocketTest(unittest.TestCase):
    def test_marker_product(self):
        # Reachable product against the literal three-place delay register.
        reached = {(0, 0, 0)}
        queue = list(reached)
        while queue:
            s, front, delay = queue.pop()
            for bit in (0, 1):
                t, read = TRIGGERS[s][bit]
                marker = Marker(front)
                new = (2*delay+int(marker.read(bit))) & 7
                self.assertEqual(read, bool(delay & 4))
                item = t, marker.state, new
                if item not in reached:
                    reached.add(item)
                    queue.append(item)
        self.assertEqual(len(reached), 46)
        self.assertEqual(len({s for s, _, _ in reached}), 46)

    def test_all_packets(self):
        # Include consecutive empty rules, wraps and failed comparisons.
        for rules in (("",), ("11",), ("", "", "10", "001", "", "0", "")):
            program = Program(rules)
            c = Pocket(program)
            buf = Buffer(program)
            for pointer in range(c.pointers):
                for z in range(4096):
                    buf._reset()
                    if not pointer:
                        buf.ok = False
                    elif pointer <= c.size:
                        buf.phase = pointer-1
                    else:
                        j = max(i for i, x in enumerate(c.starts) if x <= pointer)
                        buf.phase = (j+1) % c.size
                        buf.source, buf.offset = j, pointer-c.starts[j]
                    buf.index, buf.value = 15, z >> 1
                    report = buf.push(z & 1)
                    dest = 0
                    if buf.ok:
                        dest = buf.phase+1 if buf._done() else c.starts[buf.source]+buf.offset
                    self.assertEqual(c.packet(pointer, z), (dest, report))

    def test_all_prefixes(self):
        c = Pocket(Program(("10",)))
        seen = set()
        for i in range(16):
            for value in range(1 << max(0, i-4)):
                code = i if i < 4 else 3+(1 << (i-4))+value
                seen.add(code)
                for b in (0, 1):
                    initial = (42*4099+code)*c.pointers+1
                    state, hit = c.step(initial, b)
                    self.assertLess(state, c.count)
                    piece = state//c.pointers % 4099
                    if i < 15:
                        self.assertFalse(hit)
                        self.assertEqual(piece, i+1 if i < 4 else 3+(1 << (i-3))+2*value+b)
                    else:
                        self.assertEqual(piece, 0)
                        self.assertEqual((state % c.pointers, hit), c.packet(1, 2*value+b))
        self.assertEqual(seen, set(range(4099)))
        for state, bit in ((-1, 0), (c.count, 0), (0, 2)):
            with self.assertRaises(ValueError):
                c.step(state, bit)

    def test_reduced_windows(self):
        program = Program(("000",))
        board = panel(program)
        c = Pocket(program)
        state = c.initial
        starts = (square(program, "1", 4), block(["1"]*4), square(program, "1", 4))
        for start in starts:
            reports = []
            for e in range(start, start+256):
                head, m, tail = window(board, e)
                # Same reduced-window convention as the Solo replay.
                state %= 4099*c.pointers
                for bit in head+(0,)*(36+m % 2):
                    state, hit = c.step(state, bit)
                    self.assertFalse(hit)
                for j, bit in enumerate(tail):
                    state, hit = c.step(state, bit)
                    if hit:
                        reports.append((e, m+j))
            self.assertEqual(tuple(reports), replay(program, "1", start).reports)

    def test_size(self):
        for n, bits in ((55653601027071032, 74), (32985373999160, 63)):
            self.assertEqual((46*4099*(9+n)-1).bit_length(), bits)
