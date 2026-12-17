"""Reusable occupancy and payload ports for the cyclic tag system (0,1,01)."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM, _pair, encode as board
from research.canal.ballot_screen.canal_ballot_screen import project
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

HEAD = 0xC4E0996F6EB69FD4DE719C
SECOND = (0x2880FFDFB8477435329C, 0x2880FFDF9FEC3491329C)
FRONT = (0x6F26A341940ADB, 0x576EE0AED40ADB)


def verify():
    """Branch on both values of each new eastern boundary cell."""
    feed = (FRONT[0] << 41) | 0xB43A3761B3
    project((92, 96, feed), (125, 88, HEAD))
    project((125, 88, HEAD), (221, 56, FRONT[0]))
    project((145, 79, SECOND[1] ^ (1 << 18)), (221, 56, FRONT[1]))
    for u in (0, 1):
        project((125, 88, HEAD ^ (u << 25)), (145, 79, SECOND[u]))
        project((145, 79, SECOND[u] ^ ((1-u) << 18)), (145+(163, 176)[u], 11, 0x1A7))
        shifted = (FRONT[u] << 82) | (0xB43A3761B3 << 41) | 0x1964B51329C
        project((93, 138, shifted), (255, 88, HEAD))


def encode(p, distance=1, east=None):
    """The physical input p at d+52 and one fixed high at d+54."""
    if p not in (0, 1) or distance < 1:
        raise ValueError("use one binary input and a positive distance")
    row = board(str(1-p)+"1", distance)
    if east is None:
        return row
    return Row(row.data[:469], row.start, row.left, east)


def _boot(k, cells):
    a, b, c, d, e, _, g, h, i, _ = cells
    return (
        c+d+e, a+c+(e if b == "0" else ""), a+(b if c == "1" else "")+i,
        (a if c == "1" else "")+e+g+h, a+d+c,
        b+str(1-int(d))+(e if g == "0" else ""), (c if a == "1" else "")+e+d, c+a,
    )[k]


def _reference(p, pairs):
    """Apply edits to the logical tape just before each affected deletion."""
    word = str(p)+"11"
    for k in range(9+3*len(pairs)):
        if k >= 9:
            n, r = divmod(k-9, 3)
            u, v = pairs[n]
            if r == 0 and u:
                assert word == "01"
                word = word[1:]
            if r == 1 and v:
                assert len(word) == 1
                word = str(1-int(word))
        yield word
        if not word:
            return
        word = word[1:]+(PROGRAM.rules[k % 3] if word[0] == "1" else "")


def position(distance, n):
    """Time and station for the command at the start of round n."""
    return 641+258*n, 533*distance-164-82*n


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    flips: tuple[tuple[int, int], ...]
    probes: tuple[tuple[int, int], ...]
    inlets: tuple[int, ...]
    empty: int | None
    contact: int | None
    ack: int | None


def replay(p, prefix="", switches="00", distance=1, rounds=6, backend="auto", east=None):
    """Select any round before the receiver. Prefix bits mean paired flips."""
    field = encode(p, distance, east)
    n = len(binary(prefix))
    if 4+2*n > 13*distance:
        raise ValueError("put the sender farther east for this many repairs")
    if rounds < 1 or (p and (prefix or switches != "00")):
        raise ValueError("use positive rounds and diagnose only the continuing input")
    pairs = [(int(b), int(b)) for b in prefix] + [_pair(switches)]
    pairs += [(0, 0)]*max(0, rounds-len(pairs))
    boot = [(i, 533*distance+50, 10) for i in range(8)]
    eighth = (579, 533*distance-164+47, 4)
    checks, flips = [], []
    for m, (u, v) in enumerate(pairs):
        t, s = position(distance, m)
        checks.append(((t, s+1, 88), (t+20, s+1, 79), (t+96, s+1, 56)))
        if u:
            flips.append((t, s+26))
        if v:
            flips.append((t+20, s+19))
    horizon = max(1677*distance+600, checks[-1][-1][0]+200)
    monitor = [(i, -3, 5) for i in range(horizon+1)]
    windows = sorted(boot + [eighth] + [q for group in checks for q in group] + monitor)
    runner, views = sample(field, windows, backend, flips=flips)
    data = dict(zip(windows, views))
    commands = [(i, _boot(i, data[w])) for i, w in enumerate(boot)]
    front = data[eighth]
    commands.append((579, (front[2] if front[3] == "0" else "")+front[0]))
    probes, inlets = [], []
    for (first, second, last), (u, v) in zip(checks, pairs):
        a, b, c = data[first], data[second], data[last]
        # The raw sampling interface returns each bit immediately before a flip.
        probes.append((int(a[25]), int(b[18])))
        if not p:
            inlets.append(int(a[::-1], 2))
            assert inlets[-1] == HEAD and int(b[::-1], 2) == SECOND[u]
            if u == v:
                assert int(c[::-1], 2) == FRONT[u]
        zero = (a[24] if int(a[25]) == u else "")+a[23]
        one = str(int(b[18]) ^ v)
        two = c[1] if c[0] == "1" else ""
        commands.extend(((first[0], zero), (second[0], one), (last[0], two)))
        if not two:
            break
    assert [word for _, word in commands] == list(_reference(p, pairs))
    empty = None if commands[-1][1] else len(commands)-1
    column = "".join(data[w][0] for w in monitor)
    start = column.find("1001")
    ack = None if start < 0 else start+3
    contact = next((i for i, w in enumerate(monitor) if data[w][3:] == "01"), None)
    if empty is None:
        assert ack == 229+1677*distance and contact == ack-8
    else:
        assert ack is None and contact is None
    return Trace(runner, tuple(commands), tuple(flips), tuple(probes),
                 tuple(inlets), empty, contact, ack)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, choices=(0, 1), help="initial word p11")
    parser.add_argument("--prefix", default="", help="matched pairs before target round")
    parser.add_argument("--switches", default="00", help="target occupancy and payload edits")
    parser.add_argument("--distance", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--east", help="optional arbitrary period east of d+469")
    args = parser.parse_args()
    verify()
    result = replay(**vars(args))
    for k, (date, tape) in enumerate(result.commands):
        print(f"{k:3}  tick {date:6}  {tape or 'ε'}")
    print(f"{result.runner}  flips {result.flips}  empty command {result.empty}  "
          f"contact {result.contact}  acknowledgment {result.ack}")
