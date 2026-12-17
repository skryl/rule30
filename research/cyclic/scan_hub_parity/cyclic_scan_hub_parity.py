"""Compare a real (0,10) cyclic tag run to the Duet phase and Relay receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan.cyclic_scan import match
from research.cyclic.scan_hub.cyclic_scan_hub import Plan, Result, replay as observe
from research.general.rule30.rule30 import Program, binary


PROGRAM = Program(("0", "10"))


def parse(literal):
    raw = binary(literal)
    if len(raw) < 4 or len(raw) % 2 or not raw.endswith("01") or "1" in raw[1:-2:2]:
        raise ValueError("expected one or more pairs a0 and a final 01")
    return raw[0], Plan(raw[2:-2:2], (), (("nor", 0),))


def source(literal):
    """Retain every command through the first repeat or actual empty tape."""
    parse(literal)
    data = []
    seen = set()
    for state in PROGRAM.states(literal, 2*len(literal)+7):
        data.append(state)
        if len(data) <= len(literal):
            continue
        if not state[1] or state in seen:
            return data
        seen.add(state)
    raise AssertionError("source did not repeat or halt")


@dataclass(frozen=True)
class Receipt:
    run: Result
    generated: str
    phases: str
    halts: bool


def replay(literal, *, backend="auto", extension=0):
    d, plan = parse(literal)
    result = observe(d, plan, backend=backend, extension=extension)
    data = source(literal)
    generated = data[len(literal)][1]
    first = result.columns[0][0] if result.columns else result.relays[0][0]-12
    match(first, result.board.s, "activation")
    # The raw scan accounts for the first pair a0. Each later generated zero
    # appears as the enabled low in a physical two-tick slot.
    output = "0" if d == "1" else ""
    phase = int(d)
    phases = str(phase)
    for index, (_, _, column) in enumerate(result.columns):
        phase0, tape = data[len(literal)+len(output)]
        match(phase, phase0, ("before", index))
        match(column[2], plan.pins[index], ("request", index))
        if column[2] == "1":
            match(column[3], tape[0], ("generated zero", index))
            output += column[3]
        phase = int(column[9])
        phases += column[9]
        match(phase, data[len(literal)+len(output)][0], ("after", index))
    match(output+"10", generated, "first tape")
    match(result.relays[0][2], phase, "live phase at final 10")
    halted = not data[-1][1]
    match(result.first is not None, halted, "source halt")
    return Receipt(result, generated, phases, halted)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("literal", nargs="?", default="10100001")
    p.add_argument("--backend", default="auto")
    p.add_argument("--extension", type=int, default=0)
    a = p.parse_args()
    z = replay(**vars(a))
    print(f"Generated tape {z.generated}    prefix phases {z.phases}    halts {z.halts}")
    for t, j, column in z.run.columns:
        print(f"Tick {t}    site {j}    {column}")
    print(f"First 00 ends at −26 on tick {z.run.first}")
