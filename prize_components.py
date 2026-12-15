"""Recurrent responses to a fixed alternating Rule 30 column.

Install the optional numerical dependencies from requirements-components.txt.
See PRIZE_COMPONENTS.md for the projection argument and its limits.

    python3 prize_components.py --width 30 --mode all --growth 13 18
    python3 prize_components.py --width 40 --mode double --returns

The graph permits independent exterior bits at both ticks. Every real
right prefix follows its edges. A surviving graph path need not lift to
a single initial row.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from functools import lru_cache
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    import numpy as np


@lru_cache(maxsize=1)
def _libraries():
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components

    return np, csr_matrix, connected_components


def _lift(previous: np.ndarray, width: int) -> tuple[np.ndarray, np.ndarray]:
    """Extend every shorter prefix by both values at its new far end.

    Bit zero is the cell next to the alternating boundary. Each row of
    edges names the four successors under successive exterior inputs
    00, 01, 10, 11. A successor outside this lift has index -1.
    """
    np, _, _ = _libraries()
    high = 1 << (width - 1)
    mask = 2 * high - 1
    words = np.concatenate((previous, previous + high))
    edges = np.empty((len(words), 4), dtype=np.int32)
    # A far exterior 1 flips the last output exactly when that cell was 0.
    first = ((words << 1) ^ (words | (words >> 1))) & mask
    for bit, row in enumerate((first, first ^ (~words & high))):
        second = (((row << 1) | 1) ^ (row | (row >> 1))) & mask
        prefix = second & (high - 1)
        index = np.searchsorted(previous, prefix)
        present = previous[np.minimum(index, len(previous) - 1)] == prefix
        for other, value in enumerate((second, second ^ (~row & high))):
            dest = index + (value >> (width - 1)) * len(previous)
            edges[:, 2*bit + other] = np.where(present, dest, -1)
    return words, edges


def _graph(edges: np.ndarray):
    np, csr_matrix, _ = _libraries()
    row, col = np.where(edges >= 0)
    return csr_matrix(
        (np.ones(len(row), dtype=np.uint8), (row, edges[row, col])),
        shape=(len(edges), len(edges)),
    )


def _classes(edges: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Strong components that contain a directed cycle, including self-loops."""
    np, _, connected = _libraries()
    _, labels = connected(_graph(edges), directed=True, connection="strong")
    cyclic = np.bincount(labels) >= 2
    loops = (edges == np.arange(len(edges))[:, None]).any(axis=1)
    cyclic[labels[loops]] = True
    return labels, np.flatnonzero(cyclic)


def _restrict(words, edges, keep):
    """Induce the graph on keep, preserving -1 as the missing edge."""
    np, _, _ = _libraries()
    indices = np.flatnonzero(keep)
    lookup = np.full(len(words) + 1, -1, dtype=np.int32)
    lookup[indices] = np.arange(len(indices))
    return words[indices], lookup[edges[indices]]


def _hits(words, edges, starts, gap):
    """Endpoints of paths with gap-1 low samples then one high."""
    np, _, _ = _libraries()
    states = starts
    for j in range(1, gap + 1):
        dest = edges[states].ravel()
        dest = dest[dest >= 0]
        dest = dest[(words[dest] & 1) == (j == gap)]
        states = np.flatnonzero(np.bincount(dest, minlength=len(words)))
        if not len(states):
            break
    return states


def _longest(words, edges, high, gap):
    """Exact maximum number of consecutive gaps, or None if unbounded.

    Start with all high vertices. The endpoint map is monotone and the
    first image is a subset, so equal cardinalities imply a fixed point.
    """
    states = high
    count = 0
    while len(states):
        dest = _hits(words, edges, states, gap)
        if len(dest) == len(states):
            return None
        if not len(dest):
            return count
        states = dest
        count += 1
    return 0


@dataclass
class Component:
    words: np.ndarray
    edges: np.ndarray
    # Maximum run of each gap from 2 through 5. None means unbounded.
    runs: tuple[int | None, ...]

    def forced_period(self) -> int | None:
        """Return a period if every walk has the same response up to phase."""
        from scipy.sparse.csgraph import shortest_path

        np, _, _ = _libraries()
        distance = shortest_path(_graph(self.edges), indices=0, unweighted=True).astype(np.int64)
        row, col = np.where(self.edges >= 0)
        # Every edge advances the distance residue by one. The gcd is
        # positive since summing the differences around a cycle gives its length.
        period = np.gcd.reduce(distance[row] + 1 - distance[self.edges[row, col]])
        residues = distance % period
        high = (self.words & 1) == 1
        used = np.bincount(residues[high], minlength=period)
        if used[residues[~high]].any():
            return None
        return int(period)

    def gap_words(self, length: int) -> Iterator[tuple[int, ...]]:
        """Enumerate distinct trains of the specified number of gaps in 2..5."""
        if length < 1:
            raise ValueError("expected a positive number of gaps")
        np, _, _ = _libraries()

        def extend(states, prefix):
            # Keep extending the same stretch of zeros for all four gaps.
            for d in range(1, 6):
                dest = self.edges[states].ravel()
                dest = dest[dest >= 0]
                if not len(dest):
                    break
                if len(dest) < len(self.words) // 8:
                    dest = np.unique(dest)
                else:
                    dest = np.flatnonzero(np.bincount(dest, minlength=len(self.words)))
                high = (self.words[dest] & 1) == 1
                if d >= 2 and high.any():
                    word = prefix + (d,)
                    if len(word) == length:
                        yield word
                    else:
                        yield from extend(dest[high], word)
                states = dest[~high]

        yield from extend(np.flatnonzero(self.words & 1), ())

    def _since_five(self, starts):
        """Gap strings between two fives and the possible next endpoints."""
        np, _, _ = _libraries()
        twos, threes, fours, fives = self.runs
        if twos is None or threes != 0 or fours != 1 or fives != 1:
            raise ValueError("return enumeration requires bounded twos and isolated fours and fives")
        # After a four the only possible gap must be five. A five
        # cannot lead straight to a four. Verify these before enumerating.
        all_high = np.flatnonzero(self.words & 1)
        after_four = _hits(self.words, self.edges, all_high, 4)
        if len(_hits(self.words, self.edges, after_four, 2)):
            raise ValueError("four may be followed by two")
        if len(_hits(self.words, self.edges, starts, 4)):
            raise ValueError("five may be followed by four")
        out = {}
        for m in range(1, twos + 1):
            starts = _hits(self.words, self.edges, starts, 2)
            if not len(starts):
                break
            for suffix in ("", "4"):
                end = _hits(self.words, self.edges, starts, 4) if suffix else starts
                end = _hits(self.words, self.edges, end, 5)
                if len(end):
                    out["2"*m + suffix] = end
        return out

    def between_fives(self) -> tuple[list[str], list[str]]:
        """Return words between fives, then words following the singleton 2."""
        np, _, _ = _libraries()
        high = np.flatnonzero(self.words & 1)
        starts = _hits(self.words, self.edges, high, 5)
        words = self._since_five(starts)
        following = self._since_five(words["2"]) if "2" in words else {}
        return list(words), list(following)


def components(width: int, mode: str = "all", *, progress: bool = False) -> list[Component]:
    """Compute recurrent components by lifting from smaller widths.

    all keeps every cyclic component. mixed retains those supporting at
    least two distinct gap lengths among 2, 3, 4 and 5. double additionally
    requires an occurrence of two consecutive gaps of length 2.
    """
    if mode not in ("all", "mixed", "double"):
        raise ValueError("expected all, mixed or double")
    if not 1 <= width <= 62:
        raise ValueError("width must be between 1 and 62 for signed 64-bit words")
    np, _, _ = _libraries()
    previous = np.zeros(1, dtype=np.int64)
    for n in range(1, width + 1):
        if len(previous) > np.iinfo(np.int32).max // 2:
            raise OverflowError("too many vertices for 32-bit indices")
        words, edges = _lift(previous, n)
        labels, cyclic = _classes(edges)
        keep = np.zeros(len(words), dtype=bool)
        results = []
        for label in cyclic:
            selected = labels == label
            x, e = _restrict(words, edges, selected)
            high = np.flatnonzero(x & 1)
            runs = tuple(_longest(x, e, high, d) for d in range(2, 6))
            if mode != "all" and sum(v != 0 for v in runs) < 2:
                continue
            if mode == "double" and runs[0] in (0, 1):
                continue
            keep |= selected
            if n == width:
                results.append(Component(x, e, runs))
        previous = words[keep]
        if progress:
            print(f"width {n}, retained {len(previous)} vertices", flush=True)
        if not len(previous):
            return []
    return sorted(results, key=lambda c: -len(c.words))


def growth_power(windows: Iterable[tuple[int, ...]], limit: int = 1024) -> int | None:
    """Seek a k such that from each state all k-step continuations sum to ≤ 1.

    Append gap d at weight (100/109)^d in the overlap graph. The integer
    recurrence computes the sums with common denominator 109^(5*k).
    A return value of None leaves the proposed growth bound undecided.
    """
    graph = {}
    length = None
    for word in windows:
        if length is None:
            length = len(word)
        if not word or len(word) != length or any(d not in range(2, 6) for d in word):
            raise ValueError("expected nonempty windows of equal length with gaps in 2..5")
        d = word[-1]
        weight = 100**d * 109**(5-d)
        graph.setdefault(word[:-1], []).append((word[1:], weight))
        graph.setdefault(word[1:], [])
    if not graph:
        raise ValueError("expected at least one gap window")
    values = dict.fromkeys(graph, 1)
    denominator = 1
    for k in range(1, limit+1):
        denominator *= 109**5
        values = {v: sum(w * values[u] for u, w in edges) for v, edges in graph.items()}
        if max(values.values()) <= denominator:
            return k
        if min(values.values()) > denominator:
            break
    return None


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=12)
    parser.add_argument("--mode", choices=("all", "mixed", "double"), default="all")
    parser.add_argument("--returns", action="store_true", help="enumerate words between fives")
    parser.add_argument("--growth", type=int, nargs="+", metavar="L",
                        help="try gap window lengths L until the 109/100 growth bound holds")
    parser.add_argument("--progress", action="store_true")
    args = parser.parse_args()
    if args.width < 4 and (args.growth or args.returns):
        parser.error("gap lengths 2..5 cover all paths only from width 4")
    try:
        groups = components(args.width, args.mode, progress=args.progress)
        print("vertices  gap2  gap3  gap4  gap5  period  (* = arbitrarily long in this graph)")
        for group in groups:
            values = ["*" if x is None else str(x) for x in group.runs]
            period = group.forced_period() or "-"
            print(f"{len(group.words):8d}" + "".join(f"{x:>6}" for x in values) + f"{period:>8}")
            for length in args.growth or ():
                windows = list(group.gap_words(length))
                power = growth_power(windows)
                count = len(windows)
                unit = "window" if count == 1 else "windows"
                print(f"  {count} {unit} of {length} gaps, k = {power or 'undecided'}")
                if period == "-" and all((2, 2) in zip(w, w[1:]) for w in windows):
                    print(f"  every {length}-gap window contains 22")
                if power:
                    break
            if args.returns:
                words, following = group.between_fives()
                print("between fives", *words)
                print("after a singleton two", *following)
    except ImportError:
        parser.error("install the optional dependencies in requirements-components.txt")
    except (ValueError, OverflowError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
