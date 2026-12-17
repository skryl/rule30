"""Recover Quiet command data from the external appointment."""
from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import _date, _pair, schedule
from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.track.beacon.track_beacon import distance


def predict(k, t):
    """A generated head. For an original head XOR in original bit k."""
    if k < 0 or t < 0:
        raise ValueError("negative rank or date")
    return 1 ^ (((t+2) >> (k+1)) & 1)


def initial(k, t):
    """Low k digits of the input, little-endian."""
    if k < 0 or t < 0:
        raise ValueError("negative rank or date")
    return ((1 << (k+1))-1-(t+2) % (1 << (k+1)))//2


def current(k, t, missed=0):
    """Current numeral after the input has passed. Zero suffix is invisible."""
    if min(k, t, missed) < 0:
        raise ValueError("negative rank, date or miss count")
    return ((t+2) >> (k+1))-1-2*missed


def mask(k, t):
    if not 0 <= k < 20 or t < 0:
        raise ValueError("the reference walk supports ranks 0 through 19")
    period = 1 << (k+2)
    return (_pair(period-t % period) >> distance(k+1)) & 1


def verify(tape, rules, k, *, loss=lambda j: 0):
    """Compare the leak to the moving cell and a separate literal queue."""
    plan = schedule(tape, rules, k, loss=loss)
    t = plan.tick+1
    state = tape
    for j in range(k):
        if state:
            state = state[1:]+(rules[j % len(rules)] if state[0] == "1" else "")
    bit = int(state.startswith("1"))
    read = (_pair(_date(age(0, tape)+t, k)) >> plan.rank) & 1
    preloaded = (_pair(_date(age(0, tape), k)) >> plan.rank) & 1
    if (read != bit or preloaded ^ mask(k, t) != bit or
            predict(k, t) ^ ((number(tape) >> k) & 1) != bit or
            initial(k, t) != number(tape) % (1 << k)):
        raise AssertionError("wrong phase or initial-cell prediction")
    if len(tape) <= k:
        misses = sum(loss(j) for j in range(k+1))
        if current(k, t, misses) != number(state):
            raise AssertionError("wrong current numeral")
    return t, bit


def main():
    for tape in ("10", "01"):
        rules = ("00001", "00000")
        for loss in (lambda _: 0, lambda j: int(j == 2)):
            t, b = verify(tape, rules, 6, loss=loss)
            print(tape, "tick", t, "initial", initial(6, t), "head", b, "prediction", predict(6, t))


if __name__ == "__main__":
    main()
