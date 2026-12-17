"""A fixed 0011 detector for every input of the table (1, 1, 01), mark 1.

Use --diagnostic for a separate physical run in which just one receiving
cell is flipped after the unaltered measurement.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_relay.compass_bell_crest_relay import LEFT, TABLE, anchor, cap, end, probe, stamp
from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary, words


def layout(w):
    """Two input passes and a bounded adjustment at the edges."""
    direct = [(b, "1") for b in binary(w)[1::3]]
    es = ["1" if i % 3 == 0 else "0"
          for i, x in enumerate(w) if x == "1" and i % 3 != 1]
    if len(w) % 3 == 1:
        es = ["1"]+es+["0"]
    elif len(w) % 3 == 2 and es:
        es = es[1:]+["0"] if es[0] == "1" else ["1"]+es[1:]
    if len(es) % 2:
        es.append("1")
    return direct+list(zip(es[1::2], es[::2]))


def board(w):
    n = len(binary(w))+2
    xs = [bit(47+j) for j in range(cap(n)-9)]
    for i, (a, b) in enumerate(layout(w)):
        xs[anchor(i)+12-9] = a
        xs[anchor(i)+13-9] = b
    prefix = "".join(xs)+f"{176:08b}"[::-1]+w
    return Row(prefix+"0"*(end(n)-9-len(prefix))+"1", 9, LEFT)


@dataclass(frozen=True)
class Result:
    backend: str
    tape: str
    patch: int
    first_mark: int | None
    first_sign: int | None
    first_alarm: int | None
    contacts: int
    changed_at: int | None
    first_after_change: int | None
    head_changed: int | None
    sign_after_head: int | None
    alarm_after_head: int | None
    through: int


def source(w, contacts):
    """Direct cyclic tag execution, including the absorbing empty state."""
    heads = []
    for j, (phase, rem) in enumerate(TABLE.states(w, 3*contacts)):
        if not rem:
            break
        if phase == 1:
            heads.append(rem[0])
            if rem[0] == "1":
                return j, heads
    return None, heads+["0"]*(contacts-len(heads))


def replay(w, diagnostic=False, backend="auto", extra=2):
    """Build the patch, read the orbit, then compare with the source."""
    x = board(w)
    if extra < 0:
        raise ValueError("negative extra contact count")
    count = len(w)+2+extra
    through = 40+286*(count-1)
    windows = [(t, -2, 20) for t in range(through+1)]
    mode, rows = sample(x, windows, backend)
    sign = next((t for t, r in enumerate(rows) if r[15:] == "11101"), None)
    alarm = next((t for t, r in enumerate(rows) if r[:4] == "0011"), None)

    mark, heads = source(w, count)
    for k, head in enumerate(heads):
        t = probe(k)
        if rows[t-11][15:] != "1110"+head:
            raise AssertionError(("direct head", k, t-11))
        if rows[t-1][14] != "1" or rows[t][14] == head:
            raise AssertionError(("physical head", k, t))
    if sign != (None if mark is None else stamp(mark)-11):
        raise AssertionError(("early sign", w, sign, mark))
    if alarm != (None if mark is None else stamp(mark)+18):
        raise AssertionError(("lower detector", w, alarm, mark))

    changed = later = head_time = changed_sign = changed_alarm = None
    if diagnostic:
        changed = stamp(mark) if mark is not None else probe(len(w)+1)
        _, edited = sample(x, windows, backend, flip=(changed, 12))
        if edited[:changed+1] != rows[:changed+1]:
            raise AssertionError("intervention affected its own past")
        later = next((t for t, r in enumerate(edited) if r[:4] == "0011"), None)
        if mark is None and later != changed+18:
            raise AssertionError("lost induced alarm")
        if mark is not None and later is not None and later < changed+29:
            raise AssertionError("lost suppression interval")
        head_time = changed-11
        _, edited = sample(x, windows, backend, flip=(head_time, 17))
        if edited[:head_time+1] != rows[:head_time+1]:
            raise AssertionError("head intervention affected its own past")
        # The backend returns the pre-flip observation on this tick.
        edited[head_time] = edited[head_time][:-1]+("0" if mark is not None else "1")
        changed_sign = next((t for t, r in enumerate(edited) if r[15:] == "11101"), None)
        changed_alarm = next((t for t, r in enumerate(edited) if r[:4] == "0011"), None)
        if mark is None and (changed_sign, changed_alarm) != (head_time, head_time+29):
            raise AssertionError("lost induced head signal")
        if mark is not None:
            if changed_sign is not None and changed_sign < head_time+11:
                raise AssertionError("early sign after head suppression")
            if changed_alarm is not None and changed_alarm < head_time+40:
                raise AssertionError("early alarm after head suppression")
    return Result(mode, w, len(x.data), mark, sign, alarm, len(heads), changed, later,
                  head_time, changed_sign, changed_alarm, through)


def verify_layout(bound):
    """Compare the pair transformation alone with direct CTS execution."""
    checked = 0
    for w in words(bound):
        expected = source(w, len(w)+2)[0]
        first = next((3*i+1 for i, z in enumerate(layout(w)) if z != ("0", "1")), None)
        if first != expected:
            raise AssertionError(("transformation", w, first, expected))
        checked += 1
    return checked


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="0011010")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--all", type=int, metavar="N", help="run every tape of length up to N")
    group.add_argument("--layout", type=int, metavar="N", help="check transformation alone up to N")
    args = parser.parse_args()
    if args.layout is not None:
        print("checked layouts", verify_layout(args.layout))
    elif args.all is None:
        print(replay(args.tape, args.diagnostic, args.backend))
    else:
        total = quiet = generated = 0
        for s in words(args.all):
            record = replay(s, args.diagnostic, args.backend)
            total += 1
            if record.first_mark is None:
                quiet += 1
            elif record.first_mark >= len(s):
                generated += 1
        print("checked orbits", total, "quiet prefixes", quiet, "generated marks", generated)
