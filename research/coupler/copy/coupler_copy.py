"""Check Copy's live CTS and short post-contact Rule 30 cones separately."""
from research.coupler.overview.coupler import install
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.watch_head_canal.overview.watch_head_canal import PACKET


MARK = "0110"
QUIET = "00001000"
PROGRAM = ("", MARK, MARK, QUIET, "", MARK, "001", QUIET, "", MARK, "", QUIET)
STEM = "000000100000"
PERIOD = 1 << 27


def body(word):
    return sum((int(b)+1) << j for j, b in enumerate(word))


def source(n, control):
    """Yield live command, tape, and strobe from ordinary CTS steps and costs."""
    if n < 0 or control not in (0, 1):
        raise ValueError("expected a nonnegative index and a bit")
    tape = STEM+("1"+"0"*(6+12*n)+"1" if control else "")
    start = 2*body(tape)+5
    i = elapsed = 0
    while tape:
        if start+elapsed != (2*body(tape)+5) << i:
            raise AssertionError(("wrong age", i, tape))
        yield i, tape, elapsed
        bit, rest = tape[0], tape[1:]
        emit = PROGRAM[i % len(PROGRAM)] if bit == "1" else ""
        elapsed += ((1 if bit == "1" else 3) << i)+(body(emit) << (i+2+len(rest)))
        tape = rest+emit
        i += 1


def check(n):
    """Confirm every rewrite through two control periods past the rendezvous."""
    k = 19+12*n
    left, right = source(n, 0), source(n, 1)
    active, quiet = zip(*((next(left), next(right)) for _ in range(k+53)))
    if any(MARK in w for _, w, _ in (*active[:15], *quiet)):
        raise AssertionError("early or spurious marker")
    if quiet[k][1] != "1001" or quiet[k+4][1] != QUIET:
        raise AssertionError("bad control transition")
    if quiet[k+4][1] != quiet[k+28][1] or quiet[k+28][1] != quiet[k+52][1]:
        raise AssertionError("control lost its recurrence")
    for j in range(15, k+1, 4):
        if [w for _, w, _ in active[j:j+5]] != [MARK, "110", "10", "0"+MARK, MARK]:
            raise AssertionError(("bad regenerated copy", j))
    delay = (47 << k)-8323
    if active[k][2] != delay or quiet[k][2] != delay:
        raise AssertionError("unequal appointment")
    return (k-15)//4, PERIOD*delay


def receiver(links, bit, tail="01101001", backend="auto"):
    """Replay two ordinary rows and compare the isolated diagnostic flip."""
    due = 72+129*links
    panel = 41*links
    windows = sorted([(t, 0, 17) for t in range(due+15)]+[(42, panel+1, 11)])
    row = install(links, bit, tail)
    mode, out = sample(row, windows, backend)
    _, changed = sample(install(links, bit ^ 1, tail), windows, backend,
                        flip=(0, panel+31))
    if changed != out:
        raise AssertionError("veto did not reproduce the other trace")
    seen = dict(zip(windows, out))
    words = [seen[t, 0, 17] for t in range(due+15)]
    hit = next((t for t, w in enumerate(words) if w.startswith("01")), None)
    missing = next((t for t in range(13, len(words)) if words[t][0] != words[t-13][0]), None)
    if bit:
        if (hit, missing) != (None, None) or int(seen[42, panel+1, 11][::-1], 2) not in LOCKS[7]:
            raise AssertionError("no permanent lock")
    elif (hit, missing) != (due, due+1) or int(words[due][1:][::-1], 2) != PACKET:
        raise AssertionError("wrong arrival")
    return mode, hit, missing


if __name__ == "__main__":
    for index in (0, 1, 2, 5, 17):
        print("source", index, "earlier copies and tick", check(index))
    for count in (0, 1, 2, 5):
        for b in (0, 1):
            print("links", count, "bit", b, *receiver(count, b))
