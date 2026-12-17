"""Check a one-column early warning for the site 3 clock."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import LATE, install, verify

LEFT = "00011011000"
RIGHT = "11110110011"
CODES = {"11100": 27, "01101": 35}


@dataclass(frozen=True)
class Reading:
    through: int
    word: str | None
    lead: int | None
    forecast: int | None
    stop: int | None


def monitor(rows):
    """See only the temporal trace of site 20 through the first matching word."""
    word = ""
    for t, row in enumerate(rows):
        word = (word + row[20])[-5:]
        if word in CODES:
            return word, t, t+CODES[word]
    return None, None, None


def replay(z=LATE, cycles=160, backend="auto"):
    if cycles < 1:
        raise ValueError("expected a positive number of cycles")
    n = 11*cycles
    engine, rows = sample(install(z), [(t, 0, 28) for t in range(n)], backend)
    baseline = verify(engine, rows)
    pair = [row[19:21] for row in rows]
    cold = [LEFT[t % 11]+RIGHT[t % 11] for t in range(11)]
    word, lead, forecast = monitor(rows)
    edge = next((t for t, v in enumerate(pair) if v != cold[t % 11]), None)
    assert edge == lead
    if lead is None:
        assert baseline.launch is None
    else:
        assert baseline.launch is not None
        assert lead == 11*baseline.launch+(5 if baseline.delay == 2 else 8)
        assert pair[lead][0] == cold[lead % 11][0]
        assert pair[lead][1] != cold[lead % 11][1]
        assert forecast == 11*(baseline.launch+baseline.delay)+10
        assert baseline.stop == (forecast if forecast < n else None)
        other = 8 if baseline.delay == 2 else 5
        assert pair[lead-3:lead+1] == cold[other-3:other+1]
        assert all(pair[j:j+85] != pair[j+11:j+96] for j in range(lead, n-95))
    return Reading(n-1, word, lead, forecast, baseline.stop)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda s: int(s, 0), default=LATE)
    parser.add_argument("--neutral", action="store_true")
    parser.add_argument("--cycles", type=int, default=160)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(SEED if args.neutral else args.seed, args.cycles, args.backend))


if __name__ == "__main__":
    main()
