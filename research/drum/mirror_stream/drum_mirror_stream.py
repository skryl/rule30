"""Repeated three-cell launches, delayed reads and automatic reset."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.branches.branch import restore
from research.drum.mirror_pump.drum_mirror_pump import ENTRY, HOLD, LEAVE, MEMORY, SEED, lag
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


INITIAL = SEED % (1 << 26)
RESET = (470889,)*13 + (168369, 371043)


def script(word, n, autonomous):
    """The controlled script is independent of the requested data."""
    if len(binary(word)) != 3:
        raise ValueError("expected a group of three bits")
    lag(n)
    commands = list(ENTRY)
    if autonomous:
        k = int(word[::-1], 2)
        commands[0] = 133180 if k & 1 else 15207025
        commands[3] = (492764, 284273, 284273, 455674)[k % 4]
        commands[6] = (175395, 83541, 83541, 83541, 83541, 151596, 223725, 222589)[k]
    return tuple(commands) + (HOLD,)*(24*n) + LEAVE + RESET


@lru_cache(maxsize=8)
def strip(commands):
    """Invert 13 ticks per command. Seven high bits can specify an
    already known register prefix when preparing a western command.
    """
    west = ""
    for q in reversed(commands):
        target = west + f"{_evolve(q, 13):026b}"[::-1]
        full = restore(13, target, (0,))
        if int(full[len(west):][::-1], 2) != q:
            raise AssertionError("bad command inverse")
        west = full[:-7]
    return west


def install(requests, autonomous=True, left="0", right="0"):
    seq = tuple(q for word, n in requests for q in script(word, n, autonomous))
    west = strip(seq)
    return Row(west + f"{INITIAL:026b}"[::-1], -7-len(west), left, right)


def replay(requests, autonomous=True, backend="auto", left="0", right="0"):
    """Check the raw sites, every instruction, every hold and every reset."""
    requests = tuple(requests)
    row = install(requests, autonomous, left, right)
    checks = {}
    launches, arrivals, changes = [], [], []
    turn = 0
    for word, n in requests:
        checks[13*turn, -7-6*turn, 26] = INITIAL
        seq = script(word, n, autonomous)
        for t, q in enumerate(seq, start=turn):
            checks[13*t, -26-6*t, 19] = q % (1 << 19)
        for i, bit in enumerate(word):
            launch = (13*turn+39*i+8, -1-6*turn-18*i, 1)
            launches.append(launch)
            if not autonomous:
                _, (old,) = sample(row, [launch], backend, flips=changes)
                if old != bit:
                    changes.append(launch[:2])
            checks[launch] = int(bit)
            j = turn + 3*lag(n) + 9*i
            arrival = (13*j, -1-6*j, 1)
            arrivals.append(arrival)
            checks[arrival] = int(bit)
        for t in range(turn+25, turn+26+24*n, 8):
            checks[13*t, -7-6*t, 28] = MEMORY[int(word[::-1], 2)]
        turn += len(seq)
    checks[13*turn, -7-6*turn, 26] = INITIAL
    windows = sorted(checks)
    name, samples = sample(row, windows, backend, flips=changes)
    seen = {}
    for loc, bits in zip(windows, samples):
        value = int(bits[::-1], 2) ^ int(loc[:2] in changes)
        if value != checks[loc]:
            raise AssertionError((loc, checks[loc], value))
        seen[loc] = value
    sent = "".join(str(seen[w]) for w in launches)
    received = "".join(str(seen[w]) for w in arrivals)
    return name, sent, received, 13*turn, changes


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("words", nargs="+")
    cli.add_argument("--n", type=int, default=0, help="delay extension per group")
    cli.add_argument("--controlled", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    requests = [(word, args.n) for word in args.words]
    print("backend, launched, received, reset tick, flips")
    print(replay(requests, not args.controlled, args.backend))
