"""A stationary five-tick receiver for every discrepancy in its eastern field."""
from argparse import ArgumentParser
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

STOCK = "00111"
FILM = "01101"


def seed(site=None, suffix=""):
    """The nearest changed site is site. All higher bits may be specified freely."""
    if site is None:
        if suffix:
            raise ValueError("give a first changed site before the suffix")
        return Row("", 0, STOCK[::-1], STOCK)
    if site < 2:
        raise ValueError("the head occupies sites 0 and 1")
    low = (STOCK*(site//5+1))[:site]
    patch = low+str(1-int(STOCK[site % 5]))+binary(suffix)
    r = len(patch) % 5
    return Row(patch, 0, STOCK[::-1], STOCK[r:]+STOCK[:r])


def delays(site):
    k, r = divmod(site, 5)
    choices = [(-1,), (-1,), (0,), (1,), (1, 3, 4, 5)]
    return tuple(3*k+d for d in choices[r])


def replay(site=None, suffix="", backend="auto", silent_frames=256):
    row = seed(site, suffix)
    frames = max(delays(site))+1 if site is not None else silent_frames
    if frames <= 0:
        raise ValueError("frames must be positive")
    windows = sorted([(i, 0, 1) for i in range(5*frames)] +
                     [(5*k, -5, 8) for k in range(frames)])
    name, words = sample(row, windows, backend)
    trace = "".join(w for (_, j, _), w in zip(windows, words) if j == 0)
    miss = None
    for (t, j, _), word in zip(windows, words):
        if j == 0:
            continue
        if word[:7] != STOCK+"00":
            raise AssertionError(("stock", t, word))
        if word[-1] == "0":
            miss = t//5
            break
    found = trace.find("00")
    if site is None:
        if miss is not None or found != -1 or trace != FILM*frames:
            raise AssertionError("clock broke")
        return name, None, None
    if miss not in delays(site) or found != 5*miss+3:
        raise AssertionError(("delay", site, miss, found))
    if trace[:found+2] != FILM*miss+"01100":
        raise AssertionError("early deviation")
    return name, 5*miss, found


def nor(k, a, b, suffix="", backend="auto"):
    """Return the raw NOR bit at physical site zero, time 15k+19."""
    if k < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("give a nonnegative distance and two bits")
    site = 5*k+4
    row = seed(site, f"1{int(a)}{int(b)}1"+suffix)
    name, (word,) = sample(row, [(15*k+19, 0, 1)], backend)
    if int(word) != int(not (a or b)):
        raise AssertionError("wrong gate output")
    return name, int(word)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--site", type=int, default=5002)
    cli.add_argument("--suffix", default="")
    cli.add_argument("--quiet", action="store_true")
    args = cli.parse_args()
    print(replay(None if args.quiet else args.site, args.suffix))
