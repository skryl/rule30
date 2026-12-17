import unittest
from collections import deque
from itertools import product

from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY, PROGRAM
from research.penta.counter.penta_counter import Symbol, TRANSFER, encode, step
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll_swift.overview.penta_toll_swift import PAIR, triple
from research.penta_toll_swift.nine.penta_toll_swift_nine import Frame, Nine, contacts, panel, service
from research.penta.triad.penta_triad import Token, base, emit, visit


class SwiftAddressTests(unittest.TestCase):
    def test_all_headers(self):
        for mode, q, b in product(PAIR, (0, 1), (0, 1)):
            lamps = contacts(mode, q, b)
            self.assertEqual("".join(map(str, lamps)), triple(mode, q, b))
        for program in (TRANSFER, (("decY", 0, 0),), (("incX", 0),)):
            for a in Nine(program).tokens:
                mode, row = panel(program, a)
                for q in (0, 1):
                    lamps = contacts(mode, q, True)
                    self.assertEqual(tuple(t for t, v in zip(row, lamps) if v), emit(program, q, a))

    def test_roots_and_period(self):
        code = Nine(TRANSFER)
        for a in code.tokens:
            j = code.root(a)
            self.assertTrue(0 < j < code.period)
            self.assertTrue(code.permit(j))
            self.assertEqual(code.read(j)[0], a)
            for k in (0, 2, 8, j, j+1, code.period-1):
                self.assertEqual(code.read(k), code.read(k+47*code.period))
                self.assertEqual(code.permit(k), code.permit(k+47*code.period))

    def test_frame_changes(self):
        # Include the fixed CM2 table. No exponentially large tape is materialized.
        dummy = Token("base", Symbol("answer", ENTRY, False, ""))
        code = Nine(PROGRAM, dummy)
        self.assertEqual((code.depth, code.period), (17, 9**36))
        for token in (code.tokens[0], dummy, code.tokens[-1]):
            a = token
            j = code.root(a)
            for step in range(73):
                t, digit = code.read(j)
                self.assertEqual(t, a)
                self.assertEqual(digit == 2, step % 18 == 17)
                _, row = panel(PROGRAM, t)
                slots = [13*code.period + 9*j + 3*i + digit for i in range(3)]
                self.assertEqual([code.read(s)[0] for s in slots], list(row))
                self.assertTrue(all(code.permit(s) for s in slots))
                for s in slots:
                    for d in range(3):
                        candidate = s-digit+d
                        self.assertEqual(code.permit(candidate),
                                         candidate % 81 == 20 or d == digit)
                a = row[step % 3]
                j = slots[step % 3]

    def replay(self, program, x, visits):
        code = Nine(program)
        queue = deque(base(encode(0, x, 0)))
        offset = len(queue)*code.period
        q, last = False, 0
        events = list(service(code, 0, x, 0, visits))
        for event in events:
            self.assertLess(last, event.slot)
            self.assertTrue(code.permit(event.slot))
            self.assertEqual(queue.popleft(), event.token)
            q, children, high = visit(program, q, event.token)
            expected = [a for a in children if a is not None]
            queue.extend(expected)
            self.assertEqual(event.phase, q)
            self.assertEqual(event.pending, len(queue))
            self.assertEqual([code.read(t)[0] for t in event.sent], expected)
            self.assertEqual(event.alarm, 2*PERIOD*event.slot+ANCHOR if high else None)
            for destination in event.sent:
                self.assertEqual((destination-offset)//9, event.slot)
            last = event.slot
        return events

    def test_invalid_prefix(self):
        code = Nine(TRANSFER)
        self.assertFalse(any(code.permit(j) for j in range(18)))
        self.assertTrue(code.permit(20))
        with self.assertRaises(ValueError):
            Nine(())
        for f in (code.read, code.line, code.permit, code.installation):
            with self.assertRaises(ValueError):
                f(-1)

    def test_fixed_line(self):
        code = Nine(TRANSFER)
        for x in (0, 1, 3):
            word = base(encode(0, x, 0))
            n = len(word)*code.period
            plain = service(code, 0, x, 0, 200)
            fixed = service(code, 0, x, 0, 200, fixed=True)
            last = 0
            for i, (a, b) in enumerate(zip(plain, fixed, strict=True)):
                self.assertEqual((a.token, a.phase, a.pending, bool(a.alarm)),
                                 (b.token, b.phase, b.pending, bool(b.alarm)))
                self.assertEqual(code.seed_bit(word, b.slot), i < len(word))
                self.assertFalse(code.seed_bit(word, b.slot-1))
                self.assertLess(last, b.slot)
                last = b.slot
                if i < len(word):
                    self.assertEqual(b.slot, n + i*code.period + code.root(word[i]))
                else:
                    self.assertGreaterEqual(b.slot, code.period+9*n)
                self.assertTrue(code.permit(b.slot))
                self.assertEqual(len(a.sent), len(b.sent))
                for old, new in zip(a.sent, b.sent):
                    tap = (old-n-9*a.slot)//3
                    self.assertEqual(new, code.line(3*b.slot+tap))
                    self.assertTrue(code.permit(new))
                    self.assertEqual(code.read(old), code.read(new))

    def test_cold_restart(self):
        # The two replays keep different data. Absolute service uses a FIFO
        # of dates, while Frame forgets the past at each generation.
        for program, x, y, moves in (
            (TRANSFER, 0, 0, 5), (TRANSFER, 3, 2, 10),
            ((('decY', 0, 1), ('halt',)), 1, 3, 7),
            ((('incX', 0),), 0, 0, 12),
        ):
            code = Nine(program)
            pc = 0
            absolute = service(code, pc, x, y, 10000, fixed=True)
            frame = Frame.start(code, pc, x, y)
            origin = len(frame.dates)*code.period
            for move in range(moves):
                self.assertFalse(frame.phase)
                self.assertEqual(tuple(code.read(i)[0] for i in frame.dates), base(encode(pc, x, y)))
                self.assertGreaterEqual(frame.dates[0], 9**move)
                d, start = frame.width, origin
                op = program[pc][0]
                passes = 4 if op in ("decX", "decY") else 1
                for _ in range(passes):
                    self.assertEqual(frame.width, code.period+8*origin)
                    next_frame, alarms = frame.turn(code)
                    events = tuple(next(absolute) for _ in frame.dates)
                    self.assertEqual(tuple(e.slot-origin for e in events), frame.dates)
                    self.assertEqual(events[-1].phase, next_frame.phase)
                    self.assertEqual(tuple(t-origin-frame.width for e in events for t in e.sent),
                                     next_frame.dates)
                    self.assertEqual(tuple(e.alarm-2*PERIOD*origin for e in events if e.alarm),
                                     alarms)
                    self.assertEqual(bool(alarms), op == "halt")
                    origin += frame.width
                    frame = next_frame
                self.assertEqual(origin-start, d if passes == 1 else 820*d)
                self.assertEqual(frame.width, (9 if passes == 1 else 6561)*d)
                pc, x, y = step(program, pc, x, y)

    def test_invalid_restart(self):
        code = Nine(TRANSFER)
        frame = Frame.start(code, 0, 1, 0)
        for bad in (frame._replace(width=frame.width-1), frame._replace(dates=(0,)),
                    frame._replace(dates=(19,)), frame._replace(dates=(frame.width,)),
                    frame._replace(dates=frame.dates[:1]*2)):
            with self.assertRaises(ValueError):
                bad.turn(code)

    def test_transfer(self):
        events = self.replay(TRANSFER, 1, 125)
        hits = [i for i, e in enumerate(events) if e.alarm is not None]
        self.assertEqual(hits, list(range(78, 125)))

    def test_no_halt(self):
        events = self.replay((("incX", 0),), 0, 2000)
        self.assertFalse(any(e.alarm for e in events))
        self.assertGreater(events[-1].pending, 100)
