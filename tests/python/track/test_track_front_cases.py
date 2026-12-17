from pathlib import Path
import unittest

from research.track.front_cases.track_front_cases import bit, certificate, charge, graph, packed, seeds, terminal


class Cases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ranks = certificate()

    def test_partition(self):
        leaves = self.ranks
        file = Path(__file__).resolve().parents[3]/"Rule30"/"TrackFrontDecision.lean"
        self.assertIn(hex(packed(leaves)), file.read_text())
        self.assertEqual((len(leaves), max(leaves.values())), (2325, 99))
        self.assertEqual(max(len(x) for p, x in leaves), 17)
        # No overlap. Kraft equality for each four-cell root gives coverage.
        counts = dict.fromkeys(seeds(), 0)
        for p, x in leaves:
            for n in range(4, len(x)):
                self.assertNotIn((p, x[:n]), leaves)
            counts[p, x[:4]] += 1 << (17-len(x))
        self.assertEqual(set(counts.values()), {1 << 13})

    def test_tight_pairs(self):
        states = sorted(self.ranks)
        successors = [[] for _ in range(143)]
        for j, v in enumerate(states):
            successors[(v[0]+charge(v)) % 143].append((j, v))
        edges = graph(states)
        self.assertEqual(sum(map(len, edges)), 5295)
        for i, u in enumerate(states):
            if terminal(u):
                self.assertEqual((self.ranks[u], edges[i]), (0, []))
                continue
            # Predict all known outputs in the moving window at once.
            p, x = u
            lo = int((bit(p-2)+bit(p-1)+x)[::-1], 2)
            y = lo ^ ((lo >> 1) | (lo >> 2))
            row = []
            for j, v in successors[(p+charge(u)+39) % 143]:
                d = charge(u)-charge(v)
                if d < -1:
                    continue
                before = "".join(bit(p+38+k) for k in range(d+1))
                full = before+v[1]
                size = min(len(x), len(full))
                if y % (1 << size) == int(full[:size][::-1], 2):
                    row.append(j)
                    self.assertLess(self.ranks[v], self.ranks[u])
            self.assertEqual(sorted(edges[i]), row)
