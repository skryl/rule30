"""A literal first word, then signed carry-save columns in restarting Rule 30."""

from argparse import ArgumentParser

from research.hidden_tile.restart import hidden_tile_restart as restart
from research.general.rule30.rule30 import binary


def _even(word):
    while word:
        if len(word) <= 4:
            yield word, len(word) // 2
            return
        lead, a = word[:2]
        rest = word[2:]
        if len(rest) % 4:
            rest = "01" + rest
        a = int(a)
        high = []
        for i in range(0, len(rest), 2):
            b, c = int(rest[i]), int(rest[i + 1])
            high.append(str((a & b) | (a & c) | (b & c)))
            a ^= b ^ c
        yield lead + str(a), 1
        word = "".join(high)


def columns(word):
    """Return unchecked signed columns. Every threshold is fixed by length."""
    binary(word)
    if len(word) % 2 == 0:
        return list(_even(word))
    return list(_even(word + "0")) + list(_even(word + "1"))


def queries(fields):
    """The first field stays literal. The remaining fields use gate arithmetic."""
    words = iter(fields)
    first = binary(next(words, ""))
    data = "".join(b + b for b in first)
    return [(data, len(first))] + [job for word in words for job in columns(word)]


def install(fields):
    return restart.install(queries(fields))


def replay(fields, *, extra=68, backend="auto"):
    return restart.replay(queries(fields), extra=extra, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fields", nargs="*", metavar="WORD")
    parser.add_argument("--extra", type=int, default=68)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.fields, extra=args.extra, backend=args.backend))
