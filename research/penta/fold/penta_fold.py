"""Closed-loop replay of a Tern sender with reflecting auxiliary wires.

All stored bits advance by ordinary shifts. Nothing calculates a
future contact address from the stream of past visits.
"""
from argparse import ArgumentParser
from collections import defaultdict
from typing import NamedTuple

from research.penta.cord.penta_cord import PACKETS, seed
from research.penta.input.penta_input import direct
from research.penta.tern.penta_tern import Board, TRANSFER, contact
from research.penta.triad.penta_triad import base, encode
from research.general.recurrent.recurrent import _evolve


class Report(NamedTuple):
    visit: int
    tick: int
    site: int
    high: bool


class Run(NamedTuple):
    visits: list
    reports: list
    launches: list
    contacts: list
    admissions: list


def site(delay, n, stride=24):
    """Coordinates of one reflected branch, including its outgoing part."""
    if n >= delay:
        return -1-18*(n-delay)//stride
    return -1+min(n, delay-n)


def slot(delay, n):
    if n >= delay:
        return int((n-delay) % 4 != 0)
    return 0 if 2*n > delay else 2


def report_site(n):
    return 179-180*n//434 if n <= 434 else -1-18*(n-434)//403


def sample_board():
    """A closed synthetic three-label test, as in research/penta/tern/README.md."""
    a = base(encode(0, 0, 0))[0]
    b = base(encode(2, 0, 0))[0]
    return Board(TRANSFER, [(False, a), (False, b), (True, b)])


def branches(board, count):
    if count < 3:
        raise ValueError("the replay needs at least three initial slots")
    T = len(board.pins)
    out = defaultdict(list)
    for r, dst in board.taps.items():
        if dst == -1:
            continue
        i, label = dst
        for w, key in enumerate(board.pins):
            if key == label:
                delay = 21*(T*(count+i)+w-3*r)-8
                if delay < 1:
                    raise AssertionError("insufficient return path")
                out[r].append((w, i, delay))
    return out


def replay(board, initial, visits, *, whole=True, drop=(), cut=()):
    """All physical Tern contacts. Copy highs into shifted auxiliary lanes.

    With whole=True evolve one full cone, including every unconstrained
    site. With whole=False use the 39-tick local return on each block.
    drop suppresses visits on the final line. cut suppresses individual
    source taps (visit, block within visit) on child wires only.
    """
    if visits < 1 or any(k is not None and k not in range(len(board.keys)) for k in initial):
        raise ValueError("positive number of visits and valid initial tokens required")
    edges = branches(board, len(initial))
    timing = len(board.pins)
    blocks = timing*visits
    tape = {-18*(timing*j+w)-1 for j, key in enumerate(initial) if key is not None
            for w, label in enumerate(board.pins) if label == key}
    x = int(seed([], blocks)[::-1], 2) if whole else 0
    packet = PACKETS[0]
    stream, reports, launches, contacts, arrivals = [], [], [], [], []
    high, last, hits = set(), set(), []
    clock, marker, w = 0, -1, 0

    def move(steps):
        nonlocal clock, high, last
        high = {(a, i, n-steps) for a, i, n in high}
        arrivals.extend(sorted(clock+n for n in last if n <= steps))
        last = {n-steps for n in last if n > steps}
        clock += steps

    for remaining in range(blocks, 0, -1):
        j = len(stream)
        inputs = [i for i in range(3) if (w, i, marker+1) in high]
        onset = marker in tape
        if onset + len(inputs) > 1:
            raise AssertionError("overlapping high inputs")
        bit = int(onset or bool(inputs))
        if bit:
            contacts.append((clock, marker, w, None if onset else inputs[0]))
        if whole:
            pos = 57*remaining-1
            if (x >> pos) & 1:
                raise AssertionError("pin was already high before assignment")
            x |= bit << pos
            x = _evolve(x, 8)
            lamp = (x >> (pos-8)) & 1
        else:
            packet, lamp = contact(packet, bit)
        move(8)
        if w in board.taps:
            dst = board.taps[w]
            if lamp:
                hits.append(dst)
            distance = (-1-marker)//18
            if dst == -1:
                reports.append(Report(j, clock, marker, bool(lamp)))
                if lamp and j not in drop:
                    n = 434+403*distance
                    if report_site(n) != marker or n in last:
                        raise AssertionError("bad report insertion")
                    last.add(n)
            elif lamp and (j, w) not in cut:
                for a, i, delay in edges[w]:
                    n = delay+24*distance
                    if site(delay, n) != marker or (a, i, n) in high:
                        raise AssertionError("bad branch insertion")
                    high.add((a, i, n))
                    launches.append((clock, marker, a, i, delay))
        if whole:
            x = _evolve(x, 31)
        move(31)
        marker -= 18
        w += 1
        if w == timing:
            w = 0
            if whole:
                packet = (x >> (57*(remaining-1))) & 255
            stream.append(board.collect(hits, packet))
            hits = []
    # Deliver every bit already launched on the final line.
    if last:
        move(max(last))
    return Run(stream, reports, launches, contacts, arrivals)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--visits", type=int, default=14)
    parser.add_argument("--through", type=int, default=228000)
    parser.add_argument("--drop", nargs="*", type=int, default=[])
    parser.add_argument("--local", action="store_true")
    args = parser.parse_args()
    run = replay(sample_board(), [0, 1, 0, 1], args.visits, whole=not args.local, drop=args.drop)
    print("reports", [r for r in run.reports if r.high])
    print("receiver OR at site 179", run.admissions)
    if args.through:
        mode, trace = direct(args.through, run.admissions)
        print(mode, "first alarm end", trace.end, "first mismatch", trace.mismatch)
