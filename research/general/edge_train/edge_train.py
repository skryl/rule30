"""Three consecutive eastbound bits, received at three times the spacing.

The autonomous orbit uses three independent input masks. The controlled
experiment assigns any literal three bits on the moving ray instead.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def letters(raw):
    if len(binary(raw)) != 3:
        raise ValueError("expected three input bits")
    a, b, c = map(int, raw)
    return f"{a}{a ^ b}{a ^ c}"


def seed(raw):
    if len(binary(raw)) != 3:
        raise ValueError("expected three input bits")
    return 0x203 + sum(mask for b, mask in zip(raw, (8, 48, 384)) if b == "1")


def offset(n):
    if n < 0:
        raise ValueError("expected a nonnegative extension")
    return 16 + 8*n


def delay(n):
    return 39 + 8*n


def board(z, n, tail="0"):
    return Row(f"{z:031b}"[::-1], offset(n), "0", tail)


def actions(word, n):
    """Compile the three prescribed writes into diagnostic flips."""
    v = 0x3bd3
    flips = []
    for k, b in enumerate(word):
        j = 3+2*k
        if (v >> j) & 1 != int(b):
            flips.append((k, offset(n)+3+k))
            v ^= 1 << j
        v = (v << 2) ^ ((v << 1) | v)
    return flips


def replay(raw, n=0, backend="auto", tail="0"):
    """Return both direct one-cell outputs and the common edge after tick 37."""
    word = letters(raw)
    d = delay(n)
    send = [(k, offset(n)+3+k, 1) for k in range(3)]
    common = [(t, offset(n)-t, 31) for t in (37, 45)]
    direct = [(d+3*k, -(k % 2), 1) for k in range(3)]
    later = [(d+3*k+4, -5, 3) for k in range(3)]
    windows = sorted(send+common+direct+later)
    results = []
    for z, east, flips in ((seed(raw), tail, []), (0x3bd3, tail, actions(word, n))):
        name, samples = sample(board(z, n, east), windows, backend, flips=flips)
        got = dict(zip(windows, samples))
        sent = "".join(str(int(got[w]) ^ int(w[:2] in flips)) for w in send)
        received = "".join(got[w] for w in direct)
        again = "".join(str((0x9e >> int(got[w][::-1], 2)) & 1) for w in later)
        if sent != word or received != word or again != word:
            raise AssertionError((raw, n, sent, received, again, flips))
        if got[common[0]] != got[common[1]]:
            raise AssertionError("the edge did not return in eight ticks")
        results.append((name, sent, received, again, got[common[0]], flips))
    if results[0][4] != results[1][4]:
        raise AssertionError("the two edge prefixes do not agree by tick 37")
    return results


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("raw")
    cli.add_argument("--n", type=int, default=0)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--tail", default="0")
    args = cli.parse_args()
    print("send", [(k, offset(args.n)+3+k) for k in range(3)])
    print("receive", [(delay(args.n)+3*k, -(k % 2)) for k in range(3)])
    for kind, data in zip(("free", "assigned"), replay(args.raw, args.n, args.backend, args.tail)):
        name, sent, received, again, edge, flips = data
        print(name, kind, sent, received, again, "edge at 37", edge, "flips", flips)
