"""Compare the ten-phase queue and its stationary five-cell alarm."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.quick.islands.quick_islands import replay as replay_core

H = "10000"
FLAGS = {a: "0"*p+"1"+"0"*(9-p) for a, p in zip("1T0", (1, 2, 3))}
OUTPUT = {"1": "0"*5, "T": "0"*9+"1", "0": ""}
RULES = (H*3, FLAGS["1"], FLAGS["T"], FLAGS["0"], "", "",
         OUTPUT["1"], OUTPUT["T"], "", "")
SYMBOL = {"1": "1000", "T": "0100", "0": "0000"}


def paired(left, right):
    if len(left) != len(right) or set(left+right)-set("01"):
        raise ValueError("use two binary strings of equal length")
    return "".join(a+b+"T" for a, b in zip(left, right))


def tape(depth, letters):
    if depth < 0 or set(letters)-set(SYMBOL):
        raise ValueError("use a nonnegative depth and letters 0, 1 or T")
    return H*(2*4**depth)+"".join(FLAGS[a] for a in letters)


def timing(depth, count):
    """The control schedule depends only on depth and list length."""
    stem, elapsed = 2*4**depth, 0
    for _ in range(2*depth+1):
        elapsed += 5*stem+10*count
        stem = 3*(stem//2)
    fourth = (stem-3)//4
    return elapsed+10*(5*fourth+4+count)+5


def coded(depth, letters):
    ready = timing(depth, len(letters))
    suffix = "1"+"0"*depth+"1"+"0"*(ready//960+1)
    return "".join(SYMBOL[a] for a in letters+suffix)


@dataclass(frozen=True)
class Queue:
    ready: int
    stock: int
    steps: int
    trials: tuple[tuple[int, int, bool], ...]

    @property
    def marks(self):
        return tuple(j for j, _, marked in self.trials if marked)


def source(depth, letters, extra=16):
    """Ordinary cyclic tag steps. Verify all copied generations and the tail."""
    q = deque(tape(depth, letters))
    t = 0
    trials = []

    def advance(n, tests=None):
        nonlocal t
        for j in range(n):
            bit = q.popleft()
            phase = t % 10
            if bit == "1":
                if tests is None:
                    assert phase != 9
                else:
                    trials.append((t, next(tests), phase == 9))
                q.extend(RULES[phase])
            t += 1

    stem = 2*4**depth
    flags = "".join(FLAGS[a] for a in letters)
    for _ in range(2*depth+1):
        advance(len(q))
        stem = 3*(stem//2)
        assert "".join(q) == H*stem+flags
    payload = "".join(OUTPUT[a] for a in letters)
    advance(len(q))
    first = 3*((stem+1)//2)
    assert "".join(q) == H*first+payload
    advance(5*first)
    stock = 3*(first//2)
    assert "".join(q) == payload+H*stock and t % 10 == 5
    ready = t
    assert ready == timing(depth, len(letters))
    tests = iter(i for i, a in enumerate(letters) if a == "T")
    advance(len(payload), tests)
    assert next(tests, None) is None and "".join(q) == H*stock
    advance(10*extra)
    assert "".join(q) == H*(stock+extra)
    return Queue(ready, stock, t, tuple(trials))


def replay(depth, letters, *, flip=None, backend="auto"):
    """Compare a full physical replay with the independent queue."""
    queue = source(depth, letters)
    u = coded(depth, letters)
    if flip is not None and not 0 <= flip < len(letters):
        raise ValueError("choose a zero-based letter index for the edit")

    def write(i):
        return len(u)+2+4*i

    def alarm(i):
        return 240*(write(i)+1)+77

    result = replay_core(u, backend=backend, flip=None if flip is None else write(flip),
                         written=flip is not None)
    assert result.reports == tuple(alarm(i) for _, i, mark in queue.trials if mark)
    if flip is not None:
        assert result.edited == tuple(alarm(i) for _, i, mark in queue.trials
                                     if mark != (i >= flip))
    distance = 0
    for i, a in enumerate(letters):
        assert int(result.registers[write(i)]) == (distance % 10 == 5)
        distance += len(OUTPUT[a])
    return queue, result


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("depth", type=int)
    p.add_argument("left", help="0 for idle, 1 for toggle and T for test")
    p.add_argument("right", nargs="?", help="compare two binary strings when given")
    p.add_argument("--flip", type=int, help="invert site 7 after this letter writes")
    p.add_argument("--source-only", action="store_true")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    letters = a.left if a.right is None else paired(a.left, a.right)
    print(f"letters {letters!r}")
    if a.source_only:
        print(source(a.depth, letters))
        return
    q, r = replay(a.depth, letters, flip=a.flip, backend=a.backend)
    print(q)
    print(f"marks {q.marks}, reports {r.reports}, edited {r.edited}")
    print(f"{r.backend}, {r.cells} patch cells, through tick {r.through}")


if __name__ == "__main__":
    main()
