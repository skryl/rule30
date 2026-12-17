"""Check sparse eight-phase reports and moving-strip restarts."""

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.track.beacon.track_beacon import MARKERS, age, code, distance, walk

STAGES = {2: (30, 2, 3), 4: (20, 4, 1), 6: (10, 2, 3)}


def sparse(phase, tape):
    """Arithmetic mirror of the three physical tap readings on a live launch.

    The first two use the proved calibration. The last uses the exact
    residue of the age difference from the singleton reference.
    """
    if phase not in STAGES or not tape:
        return None
    lead, check, i = STAGES[phase]
    if (phase+len(tape)) % 4 or len(tape) < check:
        raise ValueError("inconsistent phase and raw length")
    if len(tape) == check or tape[0] != '1':
        return None
    reference = 615570+(MARKERS[i] << 21)
    rank = 3*(7+i)+1
    delta = code("", tape)-reference
    if delta % (1 << rank):
        raise ValueError("lower bits differ, not a legal high")
    return lead if (delta >> rank) % 2 == 0 else None


def reports(payload, word, cap):
    """Literal raw tape, with neither future command count nor halt date supplied."""
    result = []
    for j, (phase, tape) in enumerate(track(payload).program.states(encode(word), cap)):
        lead = sparse(phase, tape)
        if lead is not None:
            result.append((j, lead))
    return result, None if tape else j


def echo(payload, source, target, after=0, precision=18):
    """Direct Rule 30 on the moving strip after an off-schedule restart.

    Installation uses the dyadic periods. Every later tick to the reset
    is evolved explicitly. The returned strip includes rank precision-1.
    """
    if after < 0:
        raise ValueError("negative delay")
    last = distance(precision-1)
    period = 1 << precision
    a = age(0, payload, encode(source), precision) % period
    b = age(0, payload, encode(target), precision) % period
    offset = after+1+(b-a-after-1) % period
    x, y = walk(3, a), walk(3, b)
    return offset, last, x, y, walk(x, offset)


def main():
    payload = "00100"
    for w in ("00000", "10100"):
        print("word", w, "reports and first empty through command 300", reports(payload, w, 300))
    t, last, first, target, copied = echo(payload, "10100", "00000")
    mask = (2 << last)-1
    print("moving strip", -last, "to 0 at reset tick", t)
    for name, row in (("initial", first), ("target", target), ("replay", copied)):
        print(name, f"{row & mask:0{last+1}b}")


if __name__ == '__main__':
    main()
