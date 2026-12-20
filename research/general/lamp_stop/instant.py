"""Decode a whole Cadence Plane FIFO from one contact row."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits.orbits import sample
from research.quick_stop.cadence_plane.quick_stop_cadence_plane import seed
from research.quick_stop.free.quick_stop_free import install
from research.quick_stop.overview.quick_stop import cover, tick
from .station import sensors

SITES = (21, 22, 23, 27, 28, 30, 31, 32, 84, 86, 95)


@dataclass(frozen=True)
class Command:
    tape: str
    odd: bool
    halt: bool
    head: int
    write: bool

    @property
    def wait(self):
        return 17 if self.odd else 27


def decode(bits):
    """Only these eleven bits are available. One step, no recursion."""
    if len(bits) != 11 or set(bits) - {"0", "1"}:
        raise ValueError("expected eleven binary readings")
    a, b, c, d, e, f, g, h, i, j, k = map(int, bits)
    halt = not (a or b)
    odd = bool(a and (b or c))
    head = f if odd else g & i
    if halt:
        tape = ""
    elif odd:
        first = ((not c or not (b or e)) if f else
                 (not (b or g) or b and c and g))
        tape = (f"{f}{k}{g}" if first else
                str(f) + "01"*(d if f else c))
    elif a:
        tape = f"{i}{1-d}{j}{h}"
    elif g:
        second = int(not d and (not f or c))
        pair = int((not d and f) or c)
        tape = f"{i}{second}" + "01"*pair
    else:
        tape = "01" + "01"*d
    return Command(tape, odd, halt, head, bool(odd and f))


def observe(row):
    return decode("".join(row[i] for i in SITES))


def closure():
    """Check the neutral fields, including all needed eastern bits."""
    count = 0
    for z in cover(False)[0][1]:
        extra = z >> 20 & 127 == 79
        for suffix in range(16):
            x = z | suffix << 35
            for t in range(9):
                if t in (3, 8):
                    # Only sites through 31 select the recurring case.
                    # Every combination of the other four readings works.
                    for tail in product("01", repeat=4):
                        bits = "".join(str(x >> (i-1) & 1) for i in SITES[:7])
                        cmd = decode(bits + "".join(tail))
                        assert cmd.odd == (t == 8) and not cmd.halt
                        assert cmd.tape == ("1" if cmd.odd else "01") + "01"*extra
                        assert cmd.head == cmd.odd == cmd.write
                        count += 1
                x = tick(x, 0x7C3 >> t & 1)
    return count


@dataclass(frozen=True)
class Result:
    backend: str
    contacts: tuple[tuple[int, Command], ...]
    report: int | None
    gate: int


def raw(word, end, backend, edits):
    engine, rows = sample(install(seed(word)),
                          ((t, 0, 96) for t in range(end+1)),
                          backend, flips=edits)
    # The runner samples the pre-intervention row on the edit tick.
    for t, site in edits:
        r = rows[t]
        rows[t] = r[:site] + str(1-int(r[site])) + r[site+1:]
    return engine, rows


def replay(word, turns=18, *, backend="auto", edit=False):
    """The reference queue and the alarm observer never supply decoder inputs."""
    if turns < 7:
        raise ValueError("use at least seven contacts")
    if edit and word[1::2] != "00":
        raise ValueError("only the four normally halting inputs are compared")
    edits = ((30, 30),) if edit else ()
    engine, rows = raw(word, 27*turns + 80, backend, edits)
    t, tape, contacts = 3, word, []
    for j in range(turns):
        if edit and t == 30:
            tape = "1"+tape[1:]
        cmd = observe(rows[t])
        assert cmd.odd == (j % 2 == 1)
        assert cmd.tape == tape and cmd.halt == (not tape)
        contacts.append((t, cmd))
        if cmd.halt:
            break
        assert cmd.head == int(tape[0])
        assert cmd.write == (j % 2 == 1 and tape[0] == "1")
        tape = tape[1:] + ("01" if cmd.write else "")
        t += cmd.wait
    assert contacts[4][0] == 91
    gate = int(rows[91][22])
    assert rows[91][21] == "0"
    assert gate == int(edit or "1" in word[1::2])
    assert int(rows[120][3]) == 1-gate
    report = sensors(rows)
    assert report == (None if gate else 120)
    return Result(engine, tuple(contacts), report, gate)


def compare(word, *, backend="auto"):
    """Check a one-site diagnostic at the fifth contact and the two-edit rescue."""
    ordinary = replay(word, backend=backend)
    if ordinary.gate:
        _, copy = raw(word, 220, backend, ((91, 22),))
        assert sensors(copy) == 120
        return ordinary, None
    _, blocked = raw(word, 130, backend, ((91, 22),))
    assert sensors(blocked) is None
    changed = replay(word, backend=backend, edit=True)
    assert changed.contacts[0] == ordinary.contacts[0]
    assert changed.contacts[1][1].tape == "1"+word[2:]
    assert changed.contacts[2][1].tape == word[2:]+"01"
    _, rescue = raw(word, 220, backend, ((30, 30), (91, 22)))
    assert rescue[91][21:23] == "00" and sensors(rescue) == 120
    return ordinary, changed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--word", help="inspect one four-bit tape")
    args = parser.parse_args()
    print("recurrent settings checked", closure())
    words = [args.word] if args.word else map("".join, product("01", repeat=4))
    for word in words:
        normal, changed = compare(word, backend=args.backend)
        for label, run in (("ordinary", normal), ("writer changed", changed)):
            if run is None:
                continue
            print(run.backend, word, label, "gate", run.gate, "alarm", run.report,
                  "tapes", *(cmd.tape or "ε" for t, cmd in run.contacts[:7]))
        if changed:
            print("restored gate at tick 91, alarm 120")


if __name__ == "__main__":
    main()
