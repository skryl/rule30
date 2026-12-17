"""Compare native packet search with Python's independent prefix computation."""
import json
import subprocess
import unittest

from research.general.packets import wire_machine_search as search


class WireMachineSearch(unittest.TestCase):
    def test_small_complete_table(self):
        states = search.state_candidates(11)
        self.assertEqual(len(states), 5)
        packets = []

        def visit(width, prefix):
            if width == 0:
                packets.append(prefix)
            if width >= 14:
                visit(width-14, prefix+"A")
            if width >= 20:
                visit(width-20, prefix+"B")

        visit(144, "")
        self.assertEqual(len(packets), 84)
        expected = {}
        for packet in packets:
            body = "".join(search.A if x == "A" else search.B for x in packet)
            outputs = []
            for state in states:
                row = body + state
                for t in range(3, 109, 3):
                    row = search.advance(row)
                    if t in (84, 96, 108):
                        outputs.append(states.index(row[:11]) if row[:11] in states else -1)
            if sum(max(outputs[j:j+3]) >= 0 for j in range(0, len(outputs), 3)) >= 2:
                expected[packet] = outputs
        for backend in ("scalar", "auto"):
            cmd = [str(search.ROOT/"wire_machine_fast"), "144", "96", "1", backend]
            data = json.loads(subprocess.check_output(cmd+states, text=True))
            self.assertEqual(data["tested"], len(packets))
            self.assertEqual({p: row for p, *row in data["matches"]}, expected)

    def test_trit_packets(self):
        result = search.discover("weighted")
        self.assertEqual(result["tested"], 93918)
        self.assertEqual(result["states"], [
            "0000100001001001", "0000100011100001", "0110110010111001"])
        self.assertEqual(result["commands"], {
            "swap01": "BBBBABABBABAABBAAAA",
            "swap12": "BBBAABBABABBABABAAA",
            "merge": "BBBBAABBABABABABAAA",
            "P": "BBAABBBABABBABABAAA",
            "N": "BBBBABABBAAABBBAAAA",
        })


if __name__ == "__main__":
    unittest.main()
