"""Bobbin B^r P B^s on a fixed pair of exteriors with a live generated digit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, P, TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, pop, scan
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES
from research.tag_relay_apex.flip.tag_relay_apex_flip import ALTERNATE, coordinate
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES
from research.tag_relay_apex.overview.tag_relay_apex_return import period, turn
from research.tag_relay_apex.selvedge_flip.tag_relay_apex_selvedge_flip import replay as physical_pair

WORDS = {B: (10, 10, 10), P: (6, 4, 4)}
CURSOR = (4, 0, 2, 0, 1, None, 3, 4, 2, 0, 1, 4, 2, 3, 1, 3)
LAST = {
    1: State(0, (2,)), 0: State(0, (1,)), 9: State(0, (4,)),
    11: State(0, (2, 3)), 4: State(0, (3, 1)), 12: State(1, (1,)),
    3: State(1, (3,)), 5: State(2, ()),
}


def program(word):
    """Substitute one fixed triple per record and add the same final controller."""
    result = []
    for j in range(0, len(word), 5):
        key = word[j:j+5]
        if key not in WORDS:
            raise ValueError("expected five-bit B or P records")
        result.extend(WORDS[key])
    return tuple(result)+(15,)*5


def observe(packet):
    return 4 if packet & 1 or (packet >> 11 & 1) == (packet >> 16 & 1) else 2


def highs(word, count):
    """Literal binary states immediately after each high, plus the initial one."""
    t = 0
    yield scan(0, word)
    for _ in range(count):
        if "1" not in word:
            raise AssertionError("unexpected halt")
        t += word.index("1")
        word = word[word.index("1")+1:] + TABLE[t % 5]
        t += 1
        yield scan(t, word)


@dataclass(frozen=True)
class Pair:
    finish: int
    edit: tuple[int, int]
    message_bit: int
    ordinary: tuple[int, ...]
    edited: tuple[int, ...]
    changed: tuple[int, ...] | None


def replay(r, s, *, full=False, backend="auto"):
    if min(r, s) < 0 or r % 5 not in (2, 4) or (r+s) % 5:
        raise ValueError("expected r mod 5 in {2,4} and r+s a multiple of five")
    raw = B*r+P+B*s
    ks = program(raw)
    split = 3*r
    t, site = coordinate(ks[split])
    edit = sum(map(period, ks[:split]))+t, site
    finish = sum(map(period, ks))
    changed = None
    if full:
        a, b, changed = physical_pair(ks, 3, split, backend=backend)
        pair = a.phases, b.phases
        if changed != (finish+2115,):
            raise AssertionError("unexpected raw differences")
    else:
        normal, edited = [3], [3]
        for j, k in enumerate(ks):
            normal.append(turn(k, normal[-1]))
            edited.append((ALTERNATE[edited[-1]]+k) % 16 if j == split
                          else turn(k, edited[-1]))
        pair = tuple(normal), tuple(edited)
    bit = MESSAGES[pair[0][split]] & 1
    if bit != (r % 5 == 2):
        raise AssertionError("wrong received message")
    for e, history in enumerate(pair):
        if 5 in history[:-1]:
            raise AssertionError("premature phase 5")
        expected = (4 if r % 5 == 4 else 2) if not e else 6-r % 5
        tail = State(0, (expected,))
        for k in range(s+1):
            label = history[split+3+3*k]
            if (CURSOR[label], observe(PHASES[label])) != ((r+k) % 5, expected):
                raise AssertionError(("waiting high", k))
        for j, label in enumerate(history[-6:]):
            if LAST[label] != tail:
                raise AssertionError(("terminal", j, LAST[label], tail))
            if j < 5:
                tail = pop(tail)
    for k, state in enumerate(highs(raw, r+1+s+5)):
        if k <= r:
            observed = State(CURSOR[pair[0][3*k]], (3,)*(r-k)+(0,)+(3,)*s)
        elif k < r+1+s:
            label = pair[0][3*k]
            observed = State(CURSOR[label], (3,)*(r+1+s-k)+(observe(PHASES[label]),))
        else:
            observed = LAST[pair[0][3*(r+s+1)+k-(r+s+1)]]
        if observed != state:
            raise AssertionError(("binary FIFO", k, observed, state))
    return Pair(finish, edit, bit, *pair, changed)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("r", type=int)
    cli.add_argument("s", type=int)
    cli.add_argument("--full", action="store_true", help="evolve both full physical orbits")
    args = cli.parse_args()
    result = replay(args.r, args.s, full=args.full)
    print(f"Message {result.message_bit} at {result.edit}")
    print("Ordinary", result.ordinary[-6:])
    print("Edited  ", result.edited[-6:])
    print("Final visit", result.finish)
    if result.changed is not None:
        print("Column differences", result.changed)
