"""Two original taps, one marked child, two unbounded silent runs."""
from argparse import ArgumentParser
from hashlib import sha256

from research.compass_queue.overview.compass_queue import launch
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import WALL, verify_safe
from research.watch_head_canal.lane.watch_head_canal_lane import CARRIER, SEED, digits, layout, trace
from research.watch_head_canal.lane_early.watch_head_canal_lane_early import T, WIDTH, expected, locked, proposal
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import west

PROGRAM = Program(("1", "0011011000101", "1", "", "", "", ""))
TAP = (11, 12)


def letters(tape):
    if tape not in ("00", "01", "10", "11"):
        raise ValueError("supply two bits")
    return int(tape[0]), int(tape[1])


def sender(tape):
    a, b = letters(tape)
    return SEED ^ ((1-a) << 17) ^ (b << TAP[a])


def inputs(tape):
    a, b = letters(tape)
    z = sender(tape)
    y = trace(z)
    tick = 18*(385 if a else 3)
    if ((y[36] ^ z).bit_length() != 18 or (y[288] ^ z).bit_length() != TAP[a]+1
            or z >> 17 & 1 != a or z >> TAP[a] & 1 != 1-b or y[tick] >> TAP[a] & 1 != b):
        raise AssertionError("input taps")
    return 17, TAP[a], tick


def build(tape, n=0, *, full=False, backend="auto"):
    """The short cone suffices through the permanent lock or contact at T."""
    _, _, _, q, _, _ = layout(0, n)
    start = 41*n+1 if full else q-WIDTH
    western = west(q-start, backend)[1] if full else proposal()
    ring = digits(CARRIER, 36)
    row = Row(western+digits(sender(tape), 21), start, WALL, ring[21:]+ring[:21])
    if len(row.data) != (2552966 if full else WIDTH+21):
        raise AssertionError("unexpected length")
    return row


def trial(tape, n=0, *, veto=False):
    _, _, _, q, _, _ = layout(0, n)
    if veto and tape != "10":
        raise ValueError("the pass intervention is for 10")
    return (6930, q+12+6930) if veto else None


def replay(tape, n=0, *, veto=False, full=False, backend="auto"):
    """Read the raw program and the first two commands on each actual orbit."""
    _, _, _, q, _, _ = layout(0, n)
    change = trial(tape, n, veto=veto)
    row = build(tape, n, full=full, backend=backend)
    i, j, t = inputs(tape)
    windows = [(0, q+i, 1), (17, q+44+17, 15), (t, q+j+t, 1)]
    if tape == "10":
        windows.extend(((6930, q+7+6930, 1), (7362, q+7+7362, 1)))
    windows.append((T, q+T-WIDTH, WIDTH+12))
    _, values = sample(row, windows, backend, flip=change)
    if values[0]+values[2] != tape or values[1] != "100110110001011":
        raise AssertionError("wrong program or command")
    s = values[-1]
    field = int(s[-24:][::-1], 2)
    if tape == "10" and not veto:
        if s[:WIDTH] != expected() or values[3:5] != ["1", "1"] or field != 0xA23800:
            raise AssertionError("missing parent or child")
        return field, 0, None
    target = expected()
    error = next(j for j in range(WIDTH) if target[j] != s[j])
    k = (WIDTH-13-error)//41+1
    cut = WIDTH-12-41*k
    code = int(s[cut:cut+11][::-1], 2)
    if cut < 0 or s[:cut] != target[:cut] or not locked(code, k % 13):
        raise AssertionError("missing lock")
    if veto and (s[WIDTH] != "0" or values[3] != "1"):
        raise AssertionError("pass veto mismatch")
    return field, -41*k, code


def growth(tape, rounds):
    """Check source expansions independently of the physical guard."""
    a, b = letters(tape)
    if not b or rounds < 0:
        raise ValueError("expected a growing tape and nonnegative rounds")
    for k, (phase, w) in enumerate(PROGRAM.states(tape, 7+14*rounds)):
        if not w or phase == 3 and w[0] != "0":
            raise AssertionError("empty tape or unexpected mark")
        if k % 14 == 7 and len(w) != 8+2*a+k-7:
            raise AssertionError("growth law")
    return k, w


def second_end(tape):
    letters(tape)
    _, _, (_, word) = PROGRAM.states(tape, 2)
    return 18*(launch(6, word)-launch(0, tape))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", choices=("00", "01", "10", "11"))
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=16)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--veto", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    n, w = args.extra, args.tape
    if n < 0 or args.rounds < 0 or args.veto and w != "10":
        parser.error("use nonnegative parameters and reserve the pass veto for 10")
    verify_safe()
    q = layout(0, n)[3]
    i, j, t = inputs(w)
    print("Original taps at sites", q+i, q+j, "with second command at", t)
    print("Second command completes at", second_end(w))
    if w.endswith("1"):
        k, s = growth(w, args.rounds)
        print("After", k, "commands the tape has", len(s), "bits")
    full = args.full or args.scan
    field, station, code = replay(w, n, veto=args.veto, full=full, backend=args.backend)
    print("At", T, "upper field", hex(field), "station offset", station, "lock", code, flush=True)
    if full:
        row = build(w, n, full=True, backend=args.backend)
        print("ASCII patch SHA-256", sha256(row.data.encode()).hexdigest(), flush=True)
    if args.scan:
        end = layout(0, n)[-1]
        engine, event = first(row, "01", end, args.backend, flip=trial(w, n, veto=args.veto))
        print(engine, "first 01 through", end, event, flush=True)
        if event != (end if w == "10" and not args.veto else None):
            raise AssertionError("unexpected alarm")


if __name__ == "__main__":
    main()
