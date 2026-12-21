"""Run a graph program with the same 15-site occurrence test at every tick."""
from argparse import ArgumentParser

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_alarm as alarm
from research.general.complexity import parity, route


def prepare(commands):
    """Remove the single terminator used by the timed single-cell test."""
    data = "".join(map(str, commands))
    if not data.endswith("0") or set(data) - {"0", "1"}:
        raise ValueError("expected binary commands ending with the fixed 0")
    return data[:-1]


def watch(commands, backend="auto"):
    data = prepare(commands)
    panel = alarm.layout(len(data))
    engine, tick = panel.watch(data, backend=backend)
    return engine, panel.cutoff, tick


def examples():
    for y in (0, 1):
        yield f"route 0 to {y}", route.commands(2, 1, 0, 1, {(0, y)}), y == 1
    for two in (False, True):
        graph = parity.demo(two)
        yield f"path count {1+two}", parity.commands(2, 1, 0, 1, graph), not two


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for name, word, accept in examples():
        engine, end, tick = watch(word, args.backend)
        print(engine, name, "first match", tick, "through", end, flush=True)
        if tick != (end-48 if accept else None):
            raise AssertionError("stationary alarm mismatch")
