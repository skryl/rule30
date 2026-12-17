from itertools import product
import unittest

from research.moving.overview.moving import act, compile_program, discover, replay, seed, three_act, three_replay, three_seed


class MovingTests(unittest.TestCase):
    def test_search(self):
        for backend in ["scalar", "auto"]:
            self.assertEqual(discover(backend)["hits"],
                             [["0100", "1110X110Y", "3201"], ["1110", "X110Y", "1023"]])

    def test_unbounded_modes(self):
        for x, y, right in product("01", "01", ["0", "1", "01101"]):
            for mode in ["counter", "cnot"]:
                initial = seed(x+y, mode, right=right)
                events = list(replay(x+y, mode, 100, right))
                self.assertEqual(len(events), 101)
                for k, state in enumerate(events):
                    expected = (int(x)+2*int(y)-k)%4 if mode == "counter" else int(x)+2*(int(y)^(k%2 & (x=="0")))
                    self.assertEqual(state["value"], expected)
                final = list(initial.cone(-200, -196, 400))[-1]
                self.assertEqual(events[-1]["word"], "".join(map(str, final)))

    def test_commands(self):
        images = set()
        for width in range(6):
            for seq in product("01", repeat=width):
                code = "".join(seq)
                self.assertEqual(len(compile_program(code)), 6*width)
                out = []
                for x,y in product("01", repeat=2):
                    event = list(replay(x+y, "program", code=code, right="1101"))
                    expected = x+y
                    for i, c in enumerate(code):
                        self.assertEqual(event[i]["command"], c+"01110")
                        self.assertEqual(event[i]["xor"], int(expected[0])^int(expected[1]))
                        expected = act(expected,c)
                        self.assertEqual(event[i+1]["word"], expected[0]+"110"+expected[1])
                    out.append(expected)
                self.assertEqual(len(set(out)), 4)
                images.add(tuple(out))
        self.assertEqual(len(images), 8)

    def test_interventions(self):
        for x, y, target, mode in product("01", "01", "XYZ", ["program","cnot","counter"]):
            expected=x+y
            code={"program":"01100110","counter":"0"*8,"cnot":"1"*8}[mode]
            events=list(replay(x+y, mode, right="0100", code=code, edit=target+"2"))
            for k, c in enumerate(code):
                self.assertEqual(events[k]["xy"], expected)
                self.assertEqual(events[k]["command"], c+"01110")
                if k==2 and target=="X":
                    expected=str(1-int(expected[0]))+expected[1]
                if k==2 and target=="Y":
                    expected=expected[0]+str(1-int(expected[1]))
                self.assertEqual(events[k]["xor"], int(expected[0])^int(expected[1]))
                expected=act(expected,c)
                if k==2 and target=="Z":
                    expected=expected[0]+str(1-int(expected[1]))
                self.assertEqual(events[k+1]["word"], expected[0]+"110"+expected[1])


    def test_three(self):
        packets = ("011001110", "011001011", "011010000", "011010001",
                   "111001100", "111001101", "111011100", "111011111")
        for n in range(8):
            abd = format(n, "03b")
            for bit, site in enumerate([0, 2, 6]):
                baseline = three_seed(abd).data
                changed = three_seed(format(n ^ (4>>bit), "03b")).data
                self.assertEqual([i for i in range(13) if baseline[i]!=changed[i]], [site])
            for right in ["0", "1", "0110"]:
                expected = abd
                events = list(three_replay(abd, 20, right))
                self.assertEqual(len(events), 21)
                for k, event in enumerate(events):
                    self.assertEqual(event["abd"], expected)
                    self.assertEqual(event["word"], packets[int(expected, 2)])
                    if abd[0] == "0":
                        self.assertEqual(event["value"], (int(abd[1])+2*int(abd[2])+k)%4)
                    expected = three_act(expected)

    def test_toffoli(self):
        from research.moving.overview.moving import toffoli_replay, toffoli_seed

        packets = ("0100001", "0100101", "0100000", "0100111",
                   "1011010", "1011001", "1110011", "1110111")
        for n in range(8):
            abd = format(n, "03b")
            for bit, site in enumerate([0, 2, 4]):
                initial = toffoli_seed(abd).data
                changed = toffoli_seed(format(n ^ (4>>bit), "03b")).data
                self.assertEqual([i for i in range(11) if initial[i]!=changed[i]], [site])
            for right in ["0", "1", "0110"]:
                events = list(toffoli_replay(abd, 20, right))
                self.assertEqual(len(events), 21)
                for k, event in enumerate(events):
                    expected = n ^ ((k%2) & (n>=6))
                    self.assertEqual(event["abd"], format(expected, "03b"))
                    self.assertEqual(event["word"], packets[expected])
                    if abd[2]=="0":
                        self.assertEqual(event["word"][4], str(expected%2))
