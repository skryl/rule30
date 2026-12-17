"""One raw high on a fixed path, with arbitrary late translated returns."""

from argparse import ArgumentParser

from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import PERIOD, UNIT
from research.penta_toll_east.strike_grid_growth.penta_toll_east_strike_grid_growth import check as check_growth
from research.penta_toll_east.strike_grid_growth.penta_toll_east_strike_grid_growth import read_field
from research.penta_toll_east.strike_grid_order.penta_toll_east_strike_grid_order import check as check_order
from research.penta_toll_east.strike_grid_order.penta_toll_east_strike_grid_order import script


GROUP = 7*UNIT
PIN = PERIOD+19
PHASE = 6*UNIT+PIN


def site(t):
    """Address from the raw tick alone, with unrestricted jumps."""
    if t < 0:
        raise ValueError("expected a nonnegative tick")
    if t % GROUP == PHASE:
        return -8
    d = max(t.bit_length()-1, 0)
    lead = 1 << d
    p = max(t-lead, 0)
    if p % GROUP == PHASE and p+16 < d:
        return lead-8
    return t+9


def prompt(t):
    """Center of the periodic five-sample reader."""
    if t < 0:
        raise ValueError("expected a nonnegative tick")
    return -8 if t % 2 or t % GROUP == PHASE else -7


def offset(t):
    return max(0, t - (1 << max(t.bit_length()-1, 0)))


def goal(d):
    """One pin index per dyadic epoch, chosen without using input data."""
    return GROUP*offset(d)+PHASE


def center(t):
    """Center of the six-sample reader, moving at most two sites per tick."""
    if t < 0:
        raise ValueError("expected a nonnegative tick")
    d = max(t.bit_length()-1, 0)
    u, p = offset(t), goal(d)
    lag = 0
    if p+17 < d:
        lag = min(2*u, p) if u <= p else max(2*p+2-u, 0)
    return t-lag-8


def next_date(p, cut=0):
    """A late report date in compact form 2^d+p, expressed as (d,p)."""
    if p < 0 or p % GROUP != PHASE or cut < 0:
        raise ValueError("expected a direct pin date and nonnegative cutoff")
    d = (1 << (p+max(cut.bit_length()-1, 0)+18).bit_length())+p//GROUP
    if not (goal(d) == p and d > p+17):
        raise AssertionError(("wrong appointment", d, p))
    return d, p


def observes(before, after, speed, fast=False):
    """Apply only the two local words, given a pair of aligned samples.

    Each row starts one site west of the old center. In this helper
    the displacement shifts the second read onto its new footprint.
    """
    current = "011" if fast else "0111"
    return before.startswith(current) and after[1+speed:3+speed] == "10"


def tick(size):
    """Final pin date for a printed plan of the given number of slots."""
    if size < 0:
        raise ValueError("expected a nonnegative plan length")
    return GROUP*(size//7)+PHASE


def check(word, family="order"):
    """Verify direct pin selection on a full symbolic plan and the field."""
    if family == "order":
        _, reports = check_order(word)
        size = len(script(word))
    elif family == "growth":
        _, reports = check_growth(word, len(word)+30)
        size = len(word)
    else:
        raise ValueError("unknown program family")
    direct = tuple(r+19 for r in reports if site(r+19) == -8)
    end = GROUP*(size//7+1)
    if direct != ((tick(size),) if reports else ()):
        raise AssertionError(("wrong pin", size, direct, reports))
    if read_field(-8, PHASE) or GROUP % 14 or end % 14:
        raise AssertionError("an unprotected post-program sample")
    return direct


def check_echo(p, exponent):
    """Check the exact phase and address of a translated high.

    The large-tick equality of the physical bits is a Lean theorem.
    This function only computes the integer time and path geometry.
    """
    if p < 0 or p % GROUP != PHASE or exponent <= p+16:
        raise ValueError("expected a direct pin date and a sufficiently large exponent")
    jump = 1 << exponent
    if site(jump+p) != jump-8:
        raise AssertionError(("wrong returning address", p, exponent))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--family", choices=("growth", "order"), default="order")
    parser.add_argument("--verify-address", action="store_true")
    args = parser.parse_args()
    direct = check(args.word, args.family)
    if direct:
        p, = direct
        print("first high", p, "at site -8")
        print(f"later highs at 2^d+{p}, site 2^d-8, d >= {p+17}")
        d, _ = next_date(p)
        print(f"six-tap return at 2^{d}+{p}, center 2^{d}-8")
        if args.verify_address:
            check_echo(p, p+17)
            print("first returning address verified")
    else:
        print("no highs")
