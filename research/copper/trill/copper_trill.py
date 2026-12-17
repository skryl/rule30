"""Three-input parity gating of the recurring 40-command CTS latch."""
from research.copper.carillon.copper_carillon import CLEAR, HOT, FIRST, SECOND, WORDS, step
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch, replay as source
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.moving_reel.station.moving_reel_station import ANCHOR, PERIOD, replay

PAYLOAD = "11110"


def word(bits, depth=0, fill="0"):
    a, b, c = map(str, bits)
    return "".join(x + fill * ((1 << depth)-1) for x in "0"*10 + a + "000" + b + "000" + c + "00")


def maps(bits, count, wait=0):
    for i in range(count):
        if i <= wait:
            yield "0000"
            continue
        q, r = divmod((i - wait - 1) % 40, 10)
        rotate = q < 3 and r == 7 + q or q == 3 and r == 9
        toggle = q < 3 and r < 4 and (*bits, 1)[r]
        states = ((SECOND, FIRST, CLEAR, FIRST) if rotate else
                  (FIRST, CLEAR, SECOND, HOT) if toggle else
                  (FIRST, HOT, SECOND, CLEAR))
        mapping = [None] * 4
        for j, state in enumerate(states):
            mapping[WORDS.index(step(WORDS[j]))] = str(state)
        yield "".join(mapping)


def dates(alarms):
    times = set(alarms)
    answers = []
    for d in range(3):
        for t in alarms:
            if t - PERIOD in times or t + PERIOD * (4 + d) in times:
                continue
            if all(t + PERIOD * i in times for i in (1, 2, 3, 3+d)):
                answers.append(t - PERIOD*(10*d + 1))
    return tuple(sorted(answers))


def trace(bits, count=41):
    """Check the actual undelayed receiver using the literal source program and tape."""
    east = "".join(latch(PAYLOAD).program.rules) + encode(word(bits))
    return replay(WORDS[CLEAR], tuple(maps(bits, count)), east=east)


if __name__ == "__main__":
    for inputs in ((0, 1, 1), (0, 1, 0)):
        result = trace(inputs)
        print(inputs, result.backend, dates(result.alarms), result.triples[-1])
