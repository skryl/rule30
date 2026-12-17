"""Conditional writes controlled by all-zero fields on a single Rule 30 row."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def power(n):
    """A sufficient return period for n rays with a blank upper tail."""
    return 2 << max(0, n-3)


@dataclass(frozen=True)
class Gate:
    target: int
    field: str

    def __post_init__(self):
        if self.target not in (0, 1):
            raise ValueError("expected a one-bit target")
        binary(self.field)

    def apply(self, enable):
        return self.target ^ (enable and "1" not in self.field)

    def wait(self, pending):
        return power(len(pending)+len(self.field)+2)

    def pad(self, pending):
        """Target, one guard zero and literal field, followed by zeros."""
        body = pending+str(self.target)+"0"+self.field
        return body.ljust(len(pending)+2*self.wait(pending), "0")


def tape(gates, *, reserve="", limit=None):
    """Compile in reverse. Widths depend only on lengths, never bit values."""
    w = binary(reserve)
    for g in reversed(gates):
        if limit is not None and len(w)+2*g.wait(w)+1 > limit:
            raise ValueError("the encoded row exceeds the chosen replay limit")
        w = g.pad(w)
    return w


@dataclass(frozen=True)
class Entry:
    tick: int
    enable: int
    target: int
    field: str
    site: int
    result: int
    kept: int


def schedule(gates, enable, reserve=""):
    """At each stop the entire next code is present, on its original rays."""
    if enable not in (0, 1):
        raise ValueError("expected a one-bit enable")
    t, d = 0, enable
    for i, g in enumerate(gates):
        remaining = tape(gates[i+1:], reserve=reserve)
        t += g.wait(remaining)
        y = g.apply(d)
        yield Entry(t, d, g.target, g.field, t+len(remaining), y, len(remaining))
        d = y


def replay(gates, enable=1, *, rounds=1, reserve="", backend="auto", limit=65536):
    """Sample the ordinary row directly, including the pending code and guard."""
    gates = tuple(gates)
    if not gates or rounds < 1:
        raise ValueError("use a nonempty program and positive repeat count")
    code = tape(gates, reserve=reserve, limit=limit)
    entries = tuple(schedule(gates, enable, reserve))
    word = code+str(enable)
    period = power(len(word)) if rounds > 1 else 0
    if limit is not None and (rounds-1)*period+entries[-1].tick > limit:
        raise ValueError("the return time exceeds the chosen replay limit")
    points, expected = [], []
    for k in range(rounds):
        t0 = k*period
        points.append((t0, t0, len(word)))
        expected.append(word)
        for e in entries:
            tick = t0+e.tick
            points.append((tick, tick, e.kept+1))
            expected.append(word[:e.kept]+str(e.result))
    name, observed = sample(Row(word), points, backend)
    assert observed == expected
    return name, entries


def parse(text):
    if not text or text[0] not in "01":
        raise ValueError("each word starts with its target bit")
    return Gate(int(text[0]), text[1:])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("gates", nargs="+", help="target then field in increasing site order")
    p.add_argument("--enable", type=int, choices=(0, 1), default=1)
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument("--reserve", default="", help="additional unread prefix")
    p.add_argument("--limit", type=int, default=65536,
                   help="maximum replay width or tick, not a machine setting")
    a = p.parse_args()
    try:
        gates = tuple(map(parse, a.gates))
        name, entries = replay(gates, a.enable, rounds=a.rounds, reserve=a.reserve, limit=a.limit)
    except ValueError as e:
        p.error(str(e))
    print("tick  enable  target  field   site  result  preserved")
    for v in entries:
        print(v.tick, v.enable, v.target, v.field or "-", v.site, v.result, v.kept, sep="\t")
    print(f"{name} verified {a.rounds} round(s)")


if __name__ == "__main__":
    main()
