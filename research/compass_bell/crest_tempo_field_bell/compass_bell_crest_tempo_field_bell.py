"""Read one control of the literal field with a stationary six-zero test."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_pivot.compass_bell_crest_pivot import MARKER
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import dock
from research.compass_bell.crest_tempo_field.compass_bell_crest_tempo_field import PACKET, WIDTH, cells, install
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


@lru_cache(maxsize=4)
def stock(k):
    if k < 1:
        raise ValueError("need a positive round count")
    data = dock(9*k+80, 0, 1)
    if data[-1] != "0":
        raise AssertionError("receiver needs a low guard")
    data = data[:-1]
    for _ in range(k):
        data = _inverse(data, 8, "21212121".ljust(17, "0")) + cells(WIDTH, PACKET)
    if len(data) != 22923+2571*k:
        raise AssertionError("unexpected stock size")
    return data


def load(word, k):
    return Row(stock(k)+binary(word), -22070-2480*k, "01", "0")


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    controls: str
    date: int
    first: int | None
    influence: tuple[str, ...]


def replay(word, rounds, backend="auto", diagnostic=False):
    k = rounds
    row = load(word, k)
    date = 5529+620*k
    start = 853+91*k
    port = start-k+1
    probes = [(8*m, -m-WIDTH, 18) for m in range(k)] + [(8*k, -k, 9)]
    _, ref = sample(install(word), probes, backend)
    target = [(t, j+start, width) for t, j, width in probes]
    name, actual = sample(row, target, backend)
    if ref != actual:
        raise AssertionError("eastern trace diverged from the period-67 reference")
    controls = "".join(v[WIDTH+1] for v in ref[1:-1]) + ref[-1][1]

    def alarm(changes=()):
        _, hit = first(row, MARKER, date+12, backend, site=-14, flips=changes)
        if hit is None:
            lock = sample(row, [(date+12, -32, 19)], backend, flips=changes)[1][0]
            if lock != "10"*9+"1":
                raise AssertionError(("missing lock", changes, lock))
        elif hit != date:
            raise AssertionError(("unexpected date", hit, date, changes))
        return hit

    hit = alarm()
    if (hit is not None) != (controls[-1] == "1"):
        raise AssertionError("alarm disagrees with the final control")
    masks = []
    if diagnostic and k >= 2:
        if alarm([(8*k-1, port-1)]) == hit:
            raise AssertionError("last pulse failed to reverse the report")
    if diagnostic and k >= 3:
        for edits in ([], [(8*k-9, port)]):
            base = alarm(edits)
            masks.append("".join(str(int(base != alarm(edits+[(8*k-8, port+i)])))
                                 for i in (2, 3, 4)))
        if masks[0] == masks[1]:
            raise AssertionError("penultimate pulse did not alter alarm sensitivity")
    return Result(name, len(row.data), controls, date, hit, tuple(masks))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="")
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    print(replay(**vars(parser.parse_args())))
