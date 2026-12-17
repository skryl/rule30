"""Parity after arbitrarily many complete regenerative passes.

Replay the source and timing arithmetic, then reconstruct the Duet
cascade, close a finite left-moving strip by exact cycle detection,
and replay the resulting suffix on a shortened two-link receiver.
The giant preset and full stationary route are Lean results.
"""
from research.queue_dial.braid.queue_dial_braid import expand
from research.queue_veto.cargo.queue_veto_cargo import respond
from research.queue_veto.front.queue_veto_front import install, train
from research.queue_veto.wire.queue_veto_wire import age, body
from research.general.rule30.rule30 import Program, binary

PROGRAM = Program(("10", "0"))


def layout(d, label):
    """The compiler uses depth and label length, with no parity computation."""
    if d < 0:
        raise ValueError("negative depth")
    label = binary(label) or "0"
    b, w = label[0], label[1:]
    tail = "".join("1" if t == "0" else "0" for t in w) + "1"*(len(w)+1)
    bridge = "100100" if b == "1" else "010010"
    layers = ["".join("0"+c+"00" for c in w) + bridge +
              "".join("0"+c+"00" for c in tail)]
    for _ in range(d):
        layers.append(expand(layers[-1]))
    m = 2*len(w)+4+sum(map(len, layers))
    padded = label.ljust(m+1, "0")
    tape = "0"*(15*m+16) + layers[-1]
    return layers, padded, tape


def source(d, label):
    """Check every command, every full generation and both time origins."""
    label = binary(label) or "0"
    layers, padded, tape = layout(d, label)
    _, k, e, start, contact = install(padded)
    m, w = len(padded)-1, label[1:]
    new = age(0, tape)
    shift = new-e
    build, touch = start-shift, contact-shift
    release = build+9*m+10
    if not 0 < shift < start or new+release != 7 << k or new+touch != 15 << k:
        raise AssertionError("shifted flight")
    marks = {}
    i = 15*m+16
    for line in reversed(layers):
        marks[i] = line
        i += len(line)
    r = w.count("1")
    record = "0"*r + label[0]+str(1-int(label[0])) + "0"*(2*len(w)+2-r)
    marks[i] = record
    if i+len(record) != k:
        raise AssertionError("unequal pass accounting")
    parity = label.count("1") % 2
    spent, endings = 0, []
    for j, (phase, word) in enumerate(PROGRAM.states(tape, k+2)):
        if j in marks and (phase, word) != (0, marks[j]):
            raise AssertionError("bad regeneration")
        if j == i and not spent < build:
            raise AssertionError("record did not precede physical cascade")
        if j >= k:
            if not release <= spent or j == k and not spent < touch:
                raise AssertionError("read timing")
            endings.append((word, spent))
        if not word:
            break
        emit = PROGRAM.rules[phase] if word[0] == "1" else ""
        spent += ((1 if emit else 3) << j) + (body(emit) << (j+1+len(word)))
    expected = ["10", "010", "10"] if parity else ["0", ""]
    if [t for t, _ in endings] != expected:
        raise AssertionError("unexpected halt or cycle")
    if any(t+new != age(k+j, v) for j, (v, t) in enumerate(endings)):
        raise AssertionError("incorrect accumulated cost")
    if not parity and endings[-1][1] >= touch:
        raise AssertionError("late halt")
    return k, build, release, endings[0][1], touch


def arrival(pulse, ticks, width=360):
    """Exact iterate on a closed left-moving prefix, low site first."""
    mask = (1 << width)-1
    z, seen, values = pulse & mask, {}, []
    while z not in seen:
        if len(values) == ticks:
            return z
        seen[z] = len(values)
        values.append(z)
        z = ((z << 2) ^ (z | (z << 1))) & mask
    cut = seen[z]
    return values[cut+(ticks-cut) % (len(values)-cut)]


def replay(d, label, backend="auto"):
    """Reconstruct stage pins and replay the fixed placement's arrival cone."""
    _, padded, _ = layout(d, label)
    k, _, release, _, contact = source(d, label)
    pulse = train(padded)
    if contact-release != 8 << k:
        raise AssertionError("flight length")
    edge = arrival(pulse, contact-release)
    bit = edge & 1
    if bit != label.count("1") % 2:
        raise AssertionError("lost parity")
    suffix = f"{edge >> 1:0359b}"[::-1]
    if not bit:
        respond(suffix, bit, backend, veto=True)
    return respond(suffix, bit, backend)


if __name__ == "__main__":
    for depth, word in ((0, "0"), (0, "1"), (0, "01"), (0, "11"), (1, "0"), (1, "1")):
        print(depth, word, source(depth, word)[0], replay(depth, word))
