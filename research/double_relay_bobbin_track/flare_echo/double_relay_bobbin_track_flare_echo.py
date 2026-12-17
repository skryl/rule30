"""Recurrent seven-cell Flare reports, read every ordinary Rule 30 tick."""
from argparse import ArgumentParser
from bisect import bisect_left
from dataclasses import dataclass

from research.flare.first.flare_first import bit, packed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

LEGAL = tuple(sum(bit(38+i+39*t) << (i+5) for i in range(-5, 2)) for t in range(11))
QUIET = frozenset(packed(z, 7) for z in LEGAL)


def alarm(window):
    """One simultaneous spatial reading at -5 through 1. No phase input."""
    if len(binary(window)) != 7:
        raise ValueError("expected seven sites")
    return window not in QUIET


def certify():
    """The inside five sites determine the phase. Check the forced transition."""
    if len({z[1:-1] for z in QUIET}) != 11:
        raise AssertionError("ambiguous interior")
    for t, v in enumerate(LEGAL):
        row = packed(v, 7)
        if row[3:] == "0011":
            raise AssertionError("quiet row reports")
        successors = set()
        for a in range(2):
            for b in range(2):
                z = (b << 8) | (v << 1) | a
                nxt = (z ^ ((z >> 1) | (z >> 2))) % 128
                if nxt in LEGAL:
                    successors.add(nxt)
        if successors != {LEGAL[(t+1) % 11]}:
            raise AssertionError((t, successors))
    return LEGAL


@dataclass(frozen=True)
class Record:
    backend: str
    through: int
    reports: tuple[int, ...]
    checked: int

    @property
    def first(self):
        return self.reports[0] if self.reports else None


def replay(row, through, *, flips=(), backend="auto"):
    """Record all reports and check every complete recurrence interval.

    The original 0011 is visible in the same seven samples. Checking the
    moving western copies is an independent diagnostic after detection.
    """
    if through < 0:
        raise ValueError("negative horizon")
    flips = tuple(flips)
    runner, words = sample(row, ((t, -5, 7) for t in range(through+1)), backend, flips=flips)
    reports = tuple(t for t, word in enumerate(words) if alarm(word))
    first = next((t for t, word in enumerate(words) if word[3:] == "0011"), None)
    if first != next(iter(reports), None):
        raise AssertionError(("first", first, reports[:3]))
    if first is None:
        return Record(runner, through, (), 0)
    count = 1+(through-first)//39
    for k in range(count):
        i = bisect_left(reports, first+26*k)
        if i == len(reports) or reports[i] > first+39*k:
            raise AssertionError(("missing return", first, k))
    west = [(first+26*k, -2-13*k, 4) for k in range(count)]
    _, crossings = sample(row, west, backend, flips=flips)
    if any(z != "0011" for z in crossings):
        raise AssertionError("western wave")
    return Record(runner, through, reports, count)


def intercept(m, halt, *, edit=None, extra=390, backend="auto"):
    """Flip only the live probe at command edit on the draining branch."""
    from research.flare.intercept.flare_intercept import PERIOD, STEP, encode, inputs
    x = encode(inputs(m)[int(halt)])
    flips = []
    if edit is not None:
        if not halt or not 2*m+1 <= edit <= 4*m+1:
            raise ValueError("expected a generated turn or its empty appointment")
        flips.append((PERIOD*edit, 21+STEP*(4*m+1-edit)))
    return replay(x, PERIOD*(4*m+1)+40+extra, flips=flips, backend=backend)


def bobbin(n=0, *, active=True, edit=None, extra=390, backend="auto"):
    from research.flare.bobbin_two.flare_bobbin_two import install
    x = install(n, "010000" if active else "001000")
    flips = []
    if edit is not None:
        if not active or edit not in (129, 265):
            raise ValueError("expected X0 and the generated or terminal moving read")
        flips.append((edit, x.start+50+edit))
    return replay(x, 1536+26*n+extra, flips=flips, backend=backend)


def bell(word, *, diagnostic=False, extra=390, backend="auto"):
    from research.quick_library.steer_switch_bell.quick_library_steer_switch_bell import install, origin, period, place
    n = len(binary(word))
    ops = ["keep" if diagnostic or b == "0" else "clear" for b in word]
    flips = [(81*i, origin(n)-30*i-6) for i, b in enumerate(word) if diagnostic and b == "1"]
    t = period(n)
    return replay(install(ops, 1), t+2*place(t)-2+extra, flips=flips, backend=backend)


def reel(word, *, extra=390, backend="auto"):
    from research.compass_queue.flare_reel_full.compass_queue_flare_reel_full import due, install
    return replay(install(word), due(len(word))+1+extra, backend=backend)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--pairs", type=int, default=3)
    p.add_argument("--extra", type=int, default=390)
    p.add_argument("--backend", default="auto")
    p.add_argument("--bell", help="also replay the Bell attempts and identical-deck diagnostics")
    a = p.parse_args()
    if a.pairs < 1 or a.extra < 0:
        p.error("positive pair count and nonnegative extra horizon required")
    print("quiet words, -5 first", certify())
    options = dict(extra=a.extra, backend=a.backend)
    runs = [
        ("Intercept live", intercept(a.pairs, False, **options)),
        ("Intercept empty", intercept(a.pairs, True, **options)),
        ("Intercept veto", intercept(a.pairs, True, edit=2*a.pairs+1, **options)),
        ("Bobbin Y0", bobbin(active=False, **options)),
        ("Bobbin X0", bobbin(**options)),
        ("X0 edit at 129", bobbin(edit=129, **options)),
        ("X0 edit at 265", bobbin(edit=265, **options)),
    ]
    if a.bell is not None:
        runs.append(("Bell", bell(a.bell, **options)))
        runs.append(("Bell edits", bell(a.bell, diagnostic=True, **options)))
    for label, record in runs:
        print(label, "through", record.through, "first reports", record.reports[:6],
              "intervals checked", record.checked)


if __name__ == "__main__":
    main()
