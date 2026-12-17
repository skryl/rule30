"""Independent source, moving-frame period and short-return checks."""
from itertools import product

from research.queue_veto.cargo.queue_veto_cargo import respond
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.wire.queue_veto_wire import age, body
from research.general.rule30.rule30 import Program, binary


PROGRAM = Program(("10", "0"))
ORIGIN = (1 << 122) | int(wall(0)[:122], 2)


def pairs(data):
    return "".join("0"+x for x in data)


def install(labels):
    """Return the explicit arithmetic used to place the contact.

    No tag evolution, exhaustion check or activation date is used here.
    The count of high suffix bits determines the selected rank.
    """
    labels = binary(labels) or "0"
    z, w = int(labels[0]), labels[1:]
    n = len(w)
    tail = "".join(str(1-int(x)) for x in w)+"1"*(n+1)
    cells = "00"+pairs(w)+f"{z}1{1-z}0"+pairs(tail)
    k = len(cells)
    j = k+w.count("1")
    entry = age(0, cells)
    reserve = 1 << (2*(k+2*n+4)+8)
    q = 1+((1+2*z) << j)
    if not q % 13:
        q += 4 << j
    return cells, j, entry, q, reserve-entry


def source(labels):
    """Replay actual CTS commands, prices and the first full return."""
    cells, j, e, q, date = install(labels)
    labels = labels or "0"
    n, z, r = len(labels)-1, int(labels[0]), j-len(cells)
    k, end = len(cells), len(cells)+2*n+4
    rest = f"{z}{1-z}"+"0"*(2*n+2-r)
    states = list(PROGRAM.states(cells, end+2))
    if states[k] != (0, "0"*r+rest) or states[j] != (j % 2, rest):
        raise AssertionError("generated command")
    elapsed = 0
    for i, (phase, tape) in enumerate(states[:-1]):
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        elapsed += ((1 if high else 3) << i) + (body(emit) << (i+1+len(tape)))
        if elapsed+e != age(i+1, states[i+1][1]):
            raise AssertionError("duration")
        if i+1 == j:
            activation = q*elapsed
    if labels.count("1") % 2:
        if states[end] != (0, "10") or states[end+2] != states[end]:
            raise AssertionError("no return")
    elif states[end:] != [(0, "0"), (1, "")] or q*elapsed >= date:
        raise AssertionError("bad drain")
    if activation >= date or (date-activation) % (4 << j):
        raise AssertionError("out of phase")
    return activation


def walk(x, ticks):
    """Closed right-moving window. Nothing enters across its west cut."""
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def calibrate(j):
    """Only offsets through j can affect ranks at most j+1."""
    x = y = ORIGIN
    elapsed = bias = 0
    taps = []
    for k in range(j+1):
        x = walk(x, 1 << k if k else 2)
        pin = (x ^ ORIGIN).bit_length()-1
        if pin < 0 or (taps and pin >= taps[-1]):
            raise AssertionError("truncated rank")
        taps.append(pin)
        t = bias + (3 << k)
        y = walk(y, t-elapsed)
        elapsed = t
        if (y >> pin) & 1 != k % 2:
            bias += 2 << k
    return taps, bias


def survey(n, backend="auto"):
    """Run each actual source. Reduce long physical times only by
    independently replayed strip periods, then test shortened returns.
    """
    if n < 0:
        raise ValueError("expected a nonnegative suffix width")
    inputs = {"".join(p): install("".join(p)) for p in product("01", repeat=n+1)}
    maximum = max(row[1] for row in inputs.values())
    taps, bias = calibrate(maximum)
    query, times = {}, {0}
    for label, (cells, j, entry, q, date) in inputs.items():
        start = bias+q*entry
        launch = source(label)
        period = 4 << j
        take = (start % period, (start+launch) % period, (start+date) % period)
        query[label] = take
        times.update((*take, period, (bias+entry) % period))
    x, prev, samples = ORIGIN, 0, {}
    for end in sorted(times):
        x = walk(x, end-prev)
        prev = end
        samples[end] = x
    results, initial = {}, set()
    for label, (cells, j, entry, q, date) in inputs.items():
        begin, active, at = query[label]
        pin, period = taps[j], 4 << j
        if (samples[period] ^ ORIGIN) >> pin:
            raise AssertionError("bad retained-strip period")
        upper = samples[begin] >> (taps[len(cells)-1]+1)
        if upper in initial or upper != samples[(bias+entry) % period] >> (taps[len(cells)-1]+1):
            raise AssertionError("lost initial age")
        initial.add(upper)
        strip = samples[at] >> pin
        if strip != samples[active] >> pin or (strip & 1) != label.count("1") % 2:
            raise AssertionError("wrong generated reading")
        suffix = f"{strip >> 1:b}"[::-1]
        mode, alarm, miss = respond(suffix, strip & 1, backend)
        if not strip & 1:
            respond(suffix, 0, backend, veto=True)
        results[label] = (j, pin-122, source(label), date, suffix, alarm, miss, mode)
    for key, row in results.items():
        if row[4] != results[str(1-int(key[0]))+key[1:]][4]:
            raise AssertionError("unequal suffix after terminal exchange")
    return results


if __name__ == "__main__":
    for width in range(3):
        for label, row in survey(width).items():
            print(label, *row, flush=True)
