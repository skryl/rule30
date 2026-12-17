"""Monitor a selected command with the same fixed two-tick detector."""
from dataclasses import dataclass

from research.compass_queue.flare_column.compass_queue_flare_column import watch
from research.compass_queue.flare_focus.compass_queue_flare_focus import encode, schedule
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Reading:
    engine: str
    selected: int
    opens: int
    site: int
    first: int | None
    through: int


def replay(program, prefix, suffix, *, flip=False, backend="auto"):
    """Use the independent Focus compiler. The scan takes no command metadata."""
    q = schedule(program, prefix, len(suffix))
    x = encode(program, prefix, suffix)
    end = q.positive_alarm+8
    change = (q.opening, q.pin) if flip else None
    engine, values = sample(x, ((t, 2, 1) for t in range(end+1)), backend, flip=change)
    hit = watch(values)
    # Compute an independent source prediction only after scanning.
    states = list(program.states(prefix+suffix, len(prefix)))
    head = states[-1][1].startswith("1")
    if hit != (q.positive_alarm-1 if head != flip else None):
        raise AssertionError((program.rules, prefix, suffix, head, flip, hit))
    return Reading(engine, len(prefix), q.opening, q.pin, hit, end)


if __name__ == "__main__":
    for rules, prefix, suffix in [(("1", ""), "1", ""), (("0", ""), "1", ""),
                                  (("", "1"), "01", ""), (("10", ""), "1", "")]:
        for flip in (False, True):
            print(rules, prefix+suffix, "edit" if flip else "plain",
                  replay(Program(rules), prefix, suffix, flip=flip))
