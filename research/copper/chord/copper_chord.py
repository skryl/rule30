"""Independent eight-phase commands and the shared-pin stationary script."""
from research.copper.carillon.copper_carillon import WORDS, HOT, SECOND, CLEAR, PERIOD, replay, step
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.moving_reel.station.moving_reel_station import ANCHOR
from research.general.rule30.rule30 import Program

RULES = latch("010").program.rules
PROGRAM = Program(RULES[2:]+RULES[:2])


def block(h):
    d = 1 << (h+2)
    return "0"*(2*d)+"1"+"0"*(3*d-1)


def source(h, bit, commands):
    tape = str(bit)+"00000"+encode(block(h))
    return PROGRAM.states(tape, commands)


def table(i):
    out = [None] * 4
    phase = i % 40
    for s, bits in enumerate(WORDS):
        z = s
        for stages, partner in (((5, 6), CLEAR), ((15, 16), SECOND)):
            if phase in stages:
                z = partner if s == HOT else HOT if s == partner else s
        out[WORDS.index(step(bits))] = str(z)
    return "".join(out)


def initial(bit, calibration):
    return f"{1-bit}1{calibration}"


def trace(bit, calibration, commands=19):
    return replay(initial(bit, calibration), tuple(table(i) for i in range(commands)))


def reports(alarms, commands):
    seen = set(alarms)
    return tuple(t-PERIOD for t in alarms if PERIOD <= t < PERIOD*(commands-1)
                 and t-PERIOD not in seen and t+PERIOD not in seen)


if __name__ == "__main__":
    for c in range(2):
        for b in range(2):
            trial = trace(b, c)
            dates = reports(trial.alarms, 19)
            print(trial.backend, b, c, dates)
            assert dates == ((ANCHOR + PERIOD*(4+10*c),) if b else ())
