"""Compare physical pointer cells and a four-rule cyclic tag computation."""
from dataclasses import dataclass
from research.compass_bell_seven_sound.relay.compass_bell_aperture_seven_sound_relay import COLUMNS, geometry, patch
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, Row, binary

SOURCE = Program(("0", "00", "1", "0001"))


def pad(word):
    return binary(word) + ("0" if len(word) % 2 == 0 else "")


def encode(word):
    """The tag input. Its two data banks are complementary."""
    v = pad(word)
    return ("".join(f"0{b}00" for b in v) + "0010" +
            "".join(f"0{1-int(b)}00" for b in v))


def install(word, backend="auto"):
    """Use the literal input stream, without computing any source step."""
    v = pad(word) + "1"
    rig = geometry(len(v))
    bits = patch(1, v, backend)
    west = "".join(str(x & 1) for x in COLUMNS)
    return Row(f"{bits:0{rig.width}b}"[::-1], 1, west), rig


@dataclass(frozen=True)
class Report:
    backend: str
    stream: str
    phases: tuple[int, ...]
    singleton: str
    release: int
    alarm: int | None


def audit(word, backend="auto", *, check_flips=False):
    v = pad(word)
    n = len(v)
    row, r = install(word, backend)
    windows = [(t, x, 6) for t, x in r.letters]
    windows.append((r.release, r.gate, 1))
    name, reads = sample(row, windows, backend)
    phases = tuple(2*int(u[5]) for u in reads[:-1])
    stream = "".join(u[0] for u in reads[:-1])
    if stream != v+"1":
        raise AssertionError("unexpected literal stream")
    k = 10*n + 5
    states = list(SOURCE.states(encode(word), k+4))

    for j, p in enumerate(phases):
        if (4*j + len(states[4*j][1])) % 4 != p:
            raise AssertionError("write phase drift")
    for j in range(n):
        if states[4*j+1][1][0] != stream[j]:
            raise AssertionError("wrong source letter")
    s = states[k][1]
    if s != str(phases[-1]//2) or s == reads[-1]:
        raise AssertionError("wrong singleton or gate")
    drains = states[-1][1] == ""
    if not drains and states[-1] != states[k]:
        raise AssertionError("not a four-command cycle")
    _, hit = first(row, "0010", r.error, name, site=-3)
    if hit != (r.error if drains else None):
        raise AssertionError("wrong first alarm")
    if check_flips:
        for edit in [*r.letters[:-1], (r.release, r.gate)]:
            _, changed = first(row, "0010", r.error, name, site=-3, flip=edit)
            if changed != (None if drains else r.error):
                raise AssertionError(("failed intervention", edit))
    return Report(name, stream, phases, s, int(reads[-1]), hit)


if __name__ == "__main__":
    for raw in ("101", "111"):
        print(raw, audit(raw, check_flips=True))
