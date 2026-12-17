"""Read each marked head at all thirteen ticks on a single Series board."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_grid_series import compass_bell_crest_grid_series as series
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import WALL


def request(frame):
    """The current command's Boolean gate, using ordinary sites 4 through 12."""
    u, p, d, v, w, r, q, h, k = map(lambda bit: bit == "1", frame[4:13])
    if u:
        return d and ((v and ((not r and not q) or (not w and r))) or
                      (not v and w and ((not h and not k) or r or q)))
    if p:
        return True
    return not d or (not v and not w and q and (not r or h or k))


def observe(frame, tick):
    if tick in (0, 2, 4):
        return frame[4] == "0"
    if tick == 1:
        return "1" in frame[4:6]
    if tick in (3, 5):
        return frame[3] == "1"
    if tick == 7:
        return frame[1] == "0"
    if tick == 11:
        return frame[1] == "1"
    if tick == 12:
        return frame[2] == "0"
    return frame[2] == "1"


def all_inputs():
    """Ordinary Rule 30, checked for all 384 assignments through site 12."""
    cases = 0
    for seed in (4, 20, 28):
        for u in range(128):
            bits = f"{seed + 32*u:012b}"[::-1]
            x = Row(bits, 1, WALL, WALL[::-1])
            _, trace = sample(x, [(i, 0, 13) for i in range(14)], "python")
            hit = next((i for i, v in enumerate(trace) if v[:2] == "01"), None)
            value = request(trace[0])
            if hit != (11 if value else None) or (trace[10][2] == "1") != value:
                raise AssertionError((seed, u, hit, trace))
            if not value and int(trace[13][1:6][::-1], 2) not in (4, 20, 28):
                raise AssertionError((seed, u, trace[13]))
            cases += 1
    return cases


SITES = (4, 5, 4, 3, 4, 3, 2, 1, 2, 1, 2, 1, 2)
NEGATIVE = frozenset((0, 2, 4, 7, 9, 12))
DIAL = ("011110", "110001", "001011", "111010", "100011", "110110", "000101",
        "001101", "111001", "000111", "001100", "011010", "010011")


def local(frame):
    """Read sites -5 through 5. There is no time argument."""
    phase = 12 if frame[:5] == "01001" else DIAL.index(frame[:6])
    pos = 5 + SITES[phase]
    return phase, (frame[pos] == "1") != (phase in NEGATIVE)


def check_links(frame, phase, expected):
    """A local intervention, evaluated separately from the original orbit."""
    pos = 5 + SITES[phase]
    target = 5 + SITES[phase+1]
    if abs(pos-target) != 1:
        raise AssertionError(phase)
    for v in "01":
        edited = frame[:pos]+v+frame[pos+1:]
        a, b, c = map(int, edited[target-1:target+2])
        if ((a ^ (b | c)) != (phase+1 in NEGATIVE)) != ((v == "1") != (phase in NEGATIVE)):
            raise AssertionError((frame, phase, expected, v))


@dataclass(frozen=True)
class Result:
    engine: str
    commands: int
    head_reads: int
    first: int | None


def replay(h, n, mask, *, backend="auto", extra=1):
    w = series.seed(h, n, mask)
    x = series.encode(w)
    commands = series.command(h, 2**h-1)+1+extra
    engine, frames = sample(x, ((t, -5, 18 if t % 13 == 0 else 11)
                                for t in range(13*commands)), backend)
    reads = 0
    for j, (v, _) in enumerate(series.pace.heads(w, commands)):
        segment = frames[13*j:13*(j+1)]
        mark = j % 36 == series.pace.MARK
        expected = mark and v == "1"
        if request(segment[0][5:]) != expected:
            raise AssertionError(("request", j, segment[0]))
        for t, window in enumerate(segment):
            frame = window[5:]
            if local(window) != (t, expected):
                raise AssertionError(("local", j, t, window))
            if (window[4:10] == "100010") != (expected and t in (0, 5)):
                raise AssertionError(("marker", j, t, window))
            if t < 12:
                check_links(window, t, expected)
            if observe(frame, t) != expected:
                raise AssertionError(("head", j, t, frame))
            if (frame[:2] == "01") != (expected and t >= 11):
                raise AssertionError(("alarm", j, t, frame))
        reads += 13*int(mark)
        if expected:
            return Result(engine, j+1, reads, 13*j+11)
    return Result(engine, commands, reads, None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("mask")
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
