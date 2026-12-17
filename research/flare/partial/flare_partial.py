"""Sound partial alarm for every Binary Queue program, with a finite coverage test."""

from argparse import ArgumentParser

from research.flare.forest import flare_forest as forest
from research.flare.intercept.flare_intercept import clocks, PERIOD
from research.flare.mount.flare_mount import age, mount, period, read
from research.general.rule30.rule30 import binary


def proxy(rules):
    if not rules:
        raise ValueError("expected at least one appendant")
    m = len(rules)
    return tuple("1"*m if len(binary(a)) % m else a for a in rules)


def robust(rules):
    """Greatest set of phases that regenerate a marked high at every orientation."""
    if not rules:
        raise ValueError("expected at least one appendant")
    m = len(rules)
    active = set(range(m))
    for _ in range(m):
        active = {i for i in active if all(
            any(b == "1" and (e+j) % m in active for j, b in enumerate(binary(rules[i])))
            for e in range(m))}
    return active


def certified(rules):
    selected = robust(rules)
    return all(i in selected or len(rule) % len(rules) == 0
               for i, rule in enumerate(rules))


def enabled(rules, word):
    """For analysis only. The physical encoder never calls this."""
    phases = forest.mask(proxy(rules), len(word))
    return not any(b == "1" and phases[i % len(phases)] for i, b in enumerate(binary(word)))


def patch(rules, word):
    return mount(rules, proxy(rules), word)


def replay(rules, word, count=3, backend="auto"):
    q = proxy(rules)
    row = patch(rules, word)
    shape = list(map(len, rules))
    header = row.start+len(row.data)-sum(shape)
    k, r = divmod(header-21-23, 286*forest.allot(q, 1)+2)
    if r or k < len(word):
        raise AssertionError("field width")
    pins = "".join(str(row[i]) for i in forest.positions(q, k)[:len(word)])
    if pins != word:
        raise AssertionError("input mismatch")
    visits = read(row, shape, header, period(rules), age(0, pins), count, backend)
    for j, visit in enumerate(visits):
        if visit.tape != forest.source(rules, word, j)[1]:
            raise AssertionError("source mismatch")
    date = PERIOD*forest.allot(q, k)+39
    signals = clocks(row, date+1, backend)
    if signals != ((date, date+1) if enabled(rules, word) else (None, None)):
        raise AssertionError("alarm mismatch")
    return visits, signals


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--rules", default="0,")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.rules.split(","), args.word, backend=args.backend))
