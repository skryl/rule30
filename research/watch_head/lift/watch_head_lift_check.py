"""Independently decode and check every transition of the p15 pulse tables."""

from __future__ import annotations

from research import REPO_ROOT
from collections import namedtuple
from pathlib import Path
import re

from research.watch_head.lift.watch_head_lift import BELTS, WORD, signature

ROOT = REPO_ROOT / "Rule30"


def mask(w: int) -> int:
    return (1 << w)-1


def tick(x: int) -> int:
    return x ^ ((x >> 1) | (x >> 2))


def records(mod: str, name: str, count: int, size: int, chunk: int) -> list[int]:
    source = (ROOT / f"WatchHeadLift{mod}.lean").read_text()
    body = source.split(f"private def {name} ", 1)[1].split("\n\n")[0]
    pages = [int(q, 16) for q in re.findall(r"0x[0-9a-f]+", body)]
    if len(pages) != (count+chunk-1)//chunk:
        raise AssertionError(("page count", mod))
    return [(pages[i//chunk] >> (size*(i%chunk))) & mask(size) for i in range(count)]


def unpack(v: int, *widths: int) -> tuple[int, ...]:
    out = []
    for w in widths:
        out.append(v & mask(w))
        v >>= w
    if v:
        raise AssertionError(("padding", v))
    return tuple(out)


def verify_inverse() -> int:
    vectors = [unpack(v, 6, 4, 37, 6, 11, 11, 11, 11)
               for v in records("", "chunk", 1384, 100, 128)]
    for i, (w, k, x, d, *edges) in enumerate(vectors):
        assert 0 < w <= 37 and k < 15 and d <= 45 and x <= mask(w)
        a, y = signature(BELTS[k])
        new = BELTS[(k+1) % 15] & 1
        if i < 1324:
            if (a | (x & 1)) != y:
                continue
            if (w > 1 or (x & 1)) and (a ^ int(bool(x & 3))) != new:
                continue
        else:
            assert w == 37 and signature(x >> 29) == signature(BELTS[(k+1) % 15])
        for ext, j in enumerate(edges):
            r, t, z, delay, *_ = vectors[j]
            assert (k+1) % 15 == t and r <= w
            assert tick(x | (ext << w)) & mask(r) == z
            assert i >= 1324 or (j < 1324 and delay < d)
    return len(vectors)


Node = namedtuple("Node", "width phase age word refs countdown barrier probe")


def pulse_table() -> list[Node]:
    out = []
    for v in records("Wave", "page", 4368, 148, 96):
        w, k, a, x, i, j, r, s, n, f, b, p = unpack(v, 6, 4, 5, 52, 13, 13, 13, 13,
                                                       7, 7, 6, 6)
        out.append(Node(w, k, a, x, (i, j, r, s), (n, f), b, p))
    return out


def sensitive(node: Node) -> None:
    w, k, a, x, *_ = node
    far = ((x >> 30) ^ BELTS[(k+1) % 15]) & 1
    delay = 24 if far else 21
    assert a == 0 and w >= 2+2*delay
    alt = tick(x) ^ (1 << (29-far))
    for t in range(1, delay+1):
        x = tick(x)
        nominal = signature(BELTS[(k+t) % 15])
        assert signature(x) == nominal
        assert (signature(alt) == nominal) == (t < delay)
        alt = tick(alt)


def verify_pulse() -> tuple[int, int]:
    nodes = pulse_table()
    ranks = records("ControlCert", "block", 4368, 12, 256)
    controls = set()
    for index, node in enumerate(nodes):
        w, k, a, x, refs, countdown, bound, off = node
        assert 2 <= w <= 52 and 0 <= k < 15 and a <= 28 and x <= mask(w)
        assert signature(x) == signature(BELTS[k])
        assert countdown[0] < 70 and countdown[1] < 125
        assert ranks[index] <= 312
        for c, j in enumerate(refs):
            nxt = nodes[j]
            v = tick(x | (c << w))
            b0, b1 = signature(v)
            e0, e1 = signature(BELTS[(k+1) % 15])
            firing = (b0, b1) != (e0, e1)
            selected = b0 ^ e0
            if firing:
                assert selected == (b1 == e1) and BELTS[k] >> 29 == 0
                assert nxt.phase == k and nxt.width <= 30+w
                v = BELTS[k] | (v << 30)
            else:
                assert nxt.age > a and nxt.phase == (k+1) % 15 and nxt.width <= w
            assert v & mask(nxt.width) == nxt.word
            for q in range(2):
                assert nxt.countdown[q] < countdown[q] or (firing and q == selected)
            jump = 30*int(firing)
            if nxt.barrier+jump > bound+1:
                assert off+7 <= w and 42 <= bound+off and nxt.barrier+jump+off <= 51
                assert (x >> off) & 127 == int(WORD[::-1], 2)
            if ranks[j] >= ranks[index]:
                assert firing
                sensitive(nxt)
                controls.add(j)
    return len(nodes), len(controls)


if __name__ == "__main__":
    print("Inverse table", verify_inverse())
    print("Pulse table and sensitivity witnesses", verify_pulse())
