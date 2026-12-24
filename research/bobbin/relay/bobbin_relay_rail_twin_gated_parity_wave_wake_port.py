"""Compile independently variable lower data and join the live arithmetic bit."""

from argparse import ArgumentParser
from subprocess import run
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_write as write
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


wave = write.wake.wave


class Result(NamedTuple):
    backend: str
    date: int
    phase: int
    taps: tuple
    truth: str
    cases: tuple


def bits(raw, taps):
    return sum(int(raw[d]) << i for i, d in enumerate(taps))


def index(rows, taps, word, phase):
    """Triangular encoder. It needs the reference register, never the live bit."""
    if word < 0 or word >= 1 << len(taps) or phase not in range(4):
        raise ValueError("invalid phase or data word")
    k = 0
    for i, d in enumerate(taps):
        if int(rows[phase+4*k][d]) != (word >> i & 1):
            k += 1 << i
    if bits(rows[phase+4*k], taps) != word:
        raise AssertionError("wrong loaded word")
    return k


def receiver(base, phase, prefix, backend="auto"):
    """Compile the target through lane D, leaving the next lane to the debit."""
    release = wave.date(base)
    D = len(prefix)-1
    s = release+phase
    width = 48*release+56
    cycle = f"{wave.MASK[s % 4]:028b}"
    west = (cycle*((width+27)//28))[-width:]
    if not prefix or prefix[0] != west[-1]:
        raise ValueError("wrong western join")
    target = west+prefix[1:]
    trace = wave.bank.PULSE[2:]+wave.bank.PULSE*(1+base)
    drive = trace.translate(str.maketrans("012", "023"))
    proc = run([wave.REPO_ROOT / "preload_fast", backend],
               input=f"{release} {drive} {target}\n",
               check=True, capture_output=True, text=True)
    _, data = proc.stdout.splitlines()
    if len(data) != width+D:
        raise AssertionError("wrong receiver length")
    return data


def launch(base, choice, guard, phase, D, data, backend="auto"):
    """Short fixed translation and time advance to restore absolute phase."""
    release = wave.date(base)
    h = (-phase) % 4
    x = wave.launch(base, choice, guard, (), backend=backend)
    raw = Row(data+x.data[-907-x.start:], -907-len(data))
    width = 48*release+28
    start = -907-width
    left = start-D-h
    if left-h < raw.start or raw.right != "0":
        raise AssertionError("insufficient initial patch")
    length = raw.start+len(raw.data)+h-left
    _, (z,) = sample(raw, [(h, left, length)], backend=backend)
    outside = "".join(str(wave.band(0, q+20)) for q in range(width, width+28))
    if z[:28] != outside[::-1]:
        raise AssertionError("incorrect absolute phase")
    return Row(z, start, outside)


def verify(*, deep=False, backend="auto"):
    base = 1228
    release = wave.date(base)
    ref = wave.launch(696, 0, 0, (), backend=backend)
    origin = 2*wave.date(696)-908
    levels, span, wait = (3, 214256, 524288) if deep else (2, 144, 1280)
    p = write.wake.clock(levels-1)
    probes = [(s, origin-s, span+1) for s in range(release+wait, release+wait+3*p+1)]
    engine, rows = sample(ref, probes, backend=backend)
    taps = write.audit(rows, levels)
    phase, truth, _ = write.controlled(rows, taps)
    date = release-((-phase) % 4)
    d = taps[-1]
    windows = [(s, 2*release-908-s, d+1+2*(s-date)) for s in range(date, date+2*p+1)]
    cases = []
    rights = {}
    used = [set() for _ in windows]
    for word in range(1 << (levels-1)):
        k = index(rows, taps[:-1], word, phase)
        s = phase+4*k
        data = receiver(base, phase, rows[s][:d], backend=backend)
        # Both alternatives use precisely the same western receiver.
        west = None
        for choice in (0, 1):
            i, j, _, _ = wave.EXAMPLES[base][choice]
            b = int(i-int(j != 0) != 0)
            row = launch(base, choice, 0, phase, d-1, data, backend=backend)
            cut = d-908-row.start
            prefix = row.data[:cut]
            suffix = row.data[cut+2*((-phase) % 4):]
            if west is not None and prefix != west:
                raise AssertionError("receiver depends on arithmetic inputs")
            west = prefix
            if suffix != rights.setdefault(choice, suffix):
                raise AssertionError("arithmetic tail depends on word")
            _, live = sample(row, windows, backend=backend)
            for r in range(i-int(j != 0)+1):
                if int(live[15*r][-1]) != int(r != i-int(j != 0)):
                    raise AssertionError("altered arithmetic read")
            q = s if int(rows[s][d]) == b else s+p
            if bits(live[0], taps[:-1]) != word or int(live[0][d]) != b:
                raise AssertionError("wrong input")
            for u, raw in enumerate(live):
                if raw[:d+1] != rows[(q+u) % (2*p)][:d+1]:
                    raise AssertionError("the loaded prefix lost its phase")
                used[u].add(bits(raw, taps))
            result = int(live[1][d])
            if result != int(truth[word]) ^ b:
                raise AssertionError("incorrect first update")
            cases.append((word, i, j, b, result))
    if any(len(v) != 1 << levels for v in used):
        raise AssertionError("merged words")
    return Result(engine, date, phase, taps, truth, tuple(cases))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="load both data bits and one live arithmetic bit")
    print(verify(deep=parser.parse_args().deep))


if __name__ == "__main__":
    main()
