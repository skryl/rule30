"""Two counterpropagating signals on a fixed four-site exterior."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_train as train
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def layout(n, s, e, d, payload):
    if n < 0 or s not in (0, 1):
        raise ValueError("negative delay or nonbinary sender")
    receiver = train.pins(e, d) + binary(payload) + "1"
    word = train.register(1, s) + "1" + train.UNIT * (3+n) + receiver
    # Row.left indexes outwards. The sites -4 through -1 read 0001.
    return Row(word, left="1000")


def ports(e, d):
    return str(e & d) + str((1-e) & d)


def replay(n, s, e, d, payload, extra=8, backend="auto"):
    """Check the full finite word at each pass, including after the collision."""
    if extra < 0:
        raise ValueError("negative extra pass count")
    row = layout(n, s, e, d, payload)
    word = row.data
    body = word[12*(4+n):]
    result = d ^ (e & n)
    answer = s ^ (e & (1-result))
    windows, expected = [], []

    def need(t, i, data):
        windows.append((t, i, len(data)))
        expected.append(data)

    for k in range(5 + n + extra):
        t = 8*k
        need(t, -4*k-8, "00010001" + word + "000")
        if word[:11] != train.register(1, s ^ (k & 1)):
            raise AssertionError(("sender", k))
        if k and word[11:13] != ports(1, s ^ ((k-1) & 1)):
            raise AssertionError(("routing", k))
        if k < 4+n:
            if word[9+12*k:] != f"{s}11" + train.UNIT * (3+n-k) + body:
                raise AssertionError(("travel", k))
            if k >= 3 and body[:11] != train.register(e, d ^ (e & (k-3))):
                raise AssertionError(("receiver", k))
        elif k == 4+n:
            if word[9+12*k:] != f"{s ^ e}0" + body[11:]:
                raise AssertionError("collision changed storage")
            if word[11+12*k:13+12*k] != ports(e, result):
                raise AssertionError("remote ports")
            need(t+1, t+10, f"{answer}{result}")
        if k:
            need(t+1, 11-4*k, str(s ^ (k & 1)))
        word = train.send(word)
        body = train.send(body)
    engine, observations = sample(row, windows, backend)
    if len(expected) != len(observations):
        raise AssertionError("missing samples")
    for window, actual, goal in zip(windows, observations, expected):
        if actual != goal:
            raise AssertionError(("physical row", window))
    return engine, 8*(4+n)+1, answer, result, 8*(4+n+extra)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("delay", nargs="?", type=int, default=63)
    parser.add_argument("--payload", default="01100101")
    parser.add_argument("--extra", type=int, default=32)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for j in range(8):
        sender, enable, data = map(int, f"{j:03b}")
        result = replay(args.delay, sender, enable, data, args.payload, args.extra, args.backend)
        name, tick, a, b, final = result
        print(f"{name}  SED={j:03b}  delay={args.delay}  tick={tick}  pair={a}{b}  through={final}")
