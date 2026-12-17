"""Two different generated heads at the very same Rule 30 address.

Run the raw phase-loaded rows directly through the complemented contact.
The downstream Flare receiver is proved separately in PentaMatchAlarm.
"""

from research.compass.tally.compass_tally import Board
from research.flare.pin.flare_pin import place
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("00", "01"))
PANEL = Board(0, "0")
HEAD = (97120, 97081)
CONTACT = (129888, 129849)


def replay(w, backend="auto"):
    if w not in ("10", "01"):
        raise ValueError("the timing coincidence is for 10 and 01")
    b = int(w[-1])
    phase = 16 if b else 18
    age = PANEL.P*phase+1
    name, (data,) = sample(Row(PANEL.header), [(age, -age, 2*age+3)], backend)
    row = Row(data, -2*age)
    if PANEL.P != 32:
        raise AssertionError("wrong panel")
    opening = (18, 19 if b else 2451, 2459, 2523)
    depths = (15, 25, 34, 39)
    samples = {}
    for i, t in enumerate(opening):
        u = 32*(t+8**i)
        samples["h"+str(i)] = (u, u-depths[i], 1)
    if samples["h3"][:2] != HEAD:
        raise AssertionError("wrong command address")
    for i in (2, 3):
        samples["m"+str(i)] = (64352, 64352-depths[i], 1)
    samples["pin"] = (*CONTACT, 1)
    order = sorted(samples, key=samples.get)
    _, bits = sample(row, [samples[k] for k in order], name)
    z = dict(zip(order, bits, strict=True))

    states = list(PROGRAM.states(w, 4))
    if "".join(z["h"+str(i)] for i in range(4)) != "".join(t[0] for _, t in states[:4]):
        raise AssertionError("unexpected head sample")
    if (z["m2"], z["m3"], z["pin"]) != ("0", str(1-b), str(1-b)):
        raise AssertionError("mask or complementary contact failed")
    if states[4][1] != (w if b else ""):
        raise AssertionError("unexpected source outcome")
    return name, z


if __name__ == "__main__":
    for word in ("10", "01"):
        print(word, replay(word))
    t, _ = CONTACT
    print("Pin contact at", place(t), "stationary deadline", t+2*place(t)-3)
