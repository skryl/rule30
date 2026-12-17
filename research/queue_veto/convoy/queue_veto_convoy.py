"""Check the exact one-bit source family and a smaller calibration clock.

The smaller clock has a seven-bit eastern header. Its true ranks
3, 4 and 5 replace the enormous production
ranks. The terminal decision is obtained by running the two anchored
taps at the requested age. The compressed test omits the tag program.
"""
from argparse import ArgumentParser
from itertools import product

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, encode, target, trace
from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import first, sample
from research.queue_veto.delivery.queue_veto_delivery import Contact
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.general.rule30.rule30 import Program, Row


A = "101000000000"
Z = "100000010000"
PROGRAM = Target(Program(("", "", "1", A, Z, "000000", Z, "0", "", "", "", "")), 0)
HEADER = "".join(target(PROGRAM).program.rules)
HALVES = (len(HEADER)+1)//2
RATE = 1 << (HALVES.bit_length()+HALVES)


def source(n, live):
    if n < 0:
        raise ValueError("expected n >= 0")
    return "00000"+str(int(live))+"000000"+"000100000000"*(12*(n+1))+"000010000000"


def commands(n, live):
    """Replay Siren to check its exact formula at every selected launch."""
    word = source(n, live)
    width = 12*(n+1)
    first_pass = 48*(width+2)
    second_pass = 48*(2*width+3)
    trials = [second_pass+96*j+2 for j in range(n+2)]
    events = list(trace(PROGRAM, word, trials[-1]+48))
    if len(events) != trials[-1]+49:
        raise AssertionError("unexpected exhaustion")
    if events[first_pass].tape != encode("000000"*live+A*width+Z):
        raise AssertionError("first generated words")
    if any(e.burst != (not live and e.pop > first_pass) for e in events):
        raise AssertionError("false or missing Siren")
    batch = FLAG+encode("1")
    end = FLAG+encode("0")
    block = batch*6
    rules = target(PROGRAM).program.rules
    replies = "".join(rule for digit, rule in zip(block, rules) if digit == "1")
    steady = encode("010000"+Z*(width+1))
    e = age(0, encode(word))
    output = []
    for j, i in enumerate(trials):
        expected = steady if live else batch*(width-12*j)+end+replies*(2*j)
        if events[i-2].tape != expected:
            raise AssertionError("previously written packet or receipt")
        triple = events[i].tape[:3]
        if triple != ("001" if live else "100" if j == n+1 else "101"):
            raise AssertionError("incorrect triple")
        t = 13*RATE*(age(i, events[i].tape)-e)
        u = 13*RATE*(age(i+1, events[i+1].tape)-e)
        if t+12*RATE*(1 << i)+77 >= u:
            raise AssertionError("local test overruns command")
        if live and events[i+46].tape != steady:
            raise AssertionError("negative control did not restore")
        output.append((i, triple, t))
    return output


def step(x):
    return x ^ (x >> 1 | x >> 2)


def frame(x, t):
    for _ in range(t):
        x = step(x)
    return x


def drive(x, t):
    for _ in range(t):
        yield x & 3
        x = step(x)


def position(x, t):
    """Rightmost difference on a zero-extended western half-line."""
    y = x << (2*t)
    return (frame(y, t) ^ y).bit_length()-1-2*t


ROOT = 0x46
DEPTH = ROOT.bit_length()
RANK_TIMES = (8, 16, 32)


def reduced(t):
    """Fit a single genuine two-gap trial using only a clock time."""
    if t < age(2, "000"):
        raise ValueError("too early")
    root = ROOT
    root |= frame(root, age(2, "0")) & 1
    lane = frame(root, t)
    a = lane & 1
    ranks = [position(lane, v) for v in RANK_TIMES]
    head, middle, control = ranks
    if not 0 == head > middle > control:
        raise AssertionError("bad rank order")
    gap = -control
    blank = (root << gap) | int(backward("0"*gap, list(drive(root, t)))[::-1], 2)
    nominal = age(2, f"{a}00")
    anchor = blank ^ (frame(blank, nominal) & 1)
    raw = frame(anchor, t)
    b = raw & 1
    if raw != (lane << gap) | b:
        raise AssertionError("unintended corridor input")
    job = Contact(t, head, gap, a, b)
    links = job.date+1
    shift = job.mouth-31+job.date-41*links
    width = job.mouth-shift+327+533
    strip = backward(job.strip(width), list(drive(root >> 1, t)))+f"{root >> 1:0{DEPTH-1}b}"[::-1]
    if strip[:533] != wall(0)[::-1] or int(strip[-gap-DEPTH:][::-1], 2) != anchor:
        raise AssertionError("shifted nominal calibration")
    row = Row(strip[533:], -327, wall(0), "0")
    return row, job, shift, job.date+72+129*links, ranks, anchor


def verify(word, backend="auto"):
    if len(word) < 3 or word[1] != "0":
        raise ValueError("expected a zero trailer and at least three digits")
    t = age(2, word)
    row, job, shift, due, ranks, anchor = reduced(t)
    if word[:3] != f"{job.a}0{job.b}":
        raise AssertionError("wrong operands")
    low = ranks[-1]
    queries = [(k, low-shift+k, DEPTH-low) for k in (0, *RANK_TIMES, t)]
    queries += [(age(2, "0"), -shift+age(2, "0"), 1),
                (age(2, word[0]+"00"), low-shift+age(2, word[0]+"00"), 1)]
    queries.sort()
    mode, values = sample(row, queries, backend)
    record = dict(zip(queries, values))
    for r, k in zip(ranks, RANK_TIMES):
        delta = int(record[(k, low-shift+k, DEPTH-low)][::-1], 2) ^ anchor
        if delta.bit_length()-1+low != r:
            raise AssertionError("spatial rank differs on fitted row")
    observed = record[(t, low-shift+t, DEPTH-low)]
    if "".join(observed[r-low] for r in ranks) != word[:3]:
        raise AssertionError("false raw sample")
    if any(v != "0" for q, v in record.items() if q[-1] == 1):
        raise AssertionError("uncalibrated reference")
    x = t-shift
    for p, q in product((0, 1), repeat=2):
        edits = [(t, x)]*p+[(t+job.flight, x+job.flight-job.gap)]*q
        _, hit = first(row, "01", due+15, backend, flips=edits)
        if hit != (due if (job.a ^ p) and not (job.b ^ q) else None):
            raise AssertionError(("incorrect first hit", word, p, q, hit))
    return mode, ranks, anchor, due


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--n", type=int, default=1)
    args = parser.parse_args()
    print("header bits", len(HEADER), "rate exponent", RATE.bit_length()-1)
    for case in (False, True):
        seq = commands(args.n, case)
        print("launches", [(k, v, t.bit_length()) for k, v, t in seq])
    for a, b in product("01", repeat=2):
        word = a+"0"+b
        print("reduced trial", word, verify(word, args.backend))
