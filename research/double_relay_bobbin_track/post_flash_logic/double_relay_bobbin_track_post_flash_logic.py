"""Two live Rule 30 gate experiments, checked on literal orbit samples."""

from argparse import ArgumentParser
from itertools import product

from research.double_relay_bobbin_track.post_flash_data.double_relay_bobbin_track_post_flash_data import read, replay
from research.double_relay_bobbin_track.post_flash_twin.double_relay_bobbin_track_post_flash_twin import CONTACT, FIRST, bridge
from research.double_relay_bobbin_track.post_flash_wheel.double_relay_bobbin_track_post_flash_wheel import check
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def stationary(a, b, e=0, f=0, *, backend="auto"):
    """One unmodified column after optional interventions on the moving heads."""
    raw = replay(a, b, e, f, through=4679, backend=backend).column
    pair = read(raw)
    expected = int(not any(pair))
    i = raw.index("00") + 1
    if int(raw[i + 4651]) != expected:
        raise AssertionError("unexpected NOR")
    return pair + (expected,)


def pins(a, c, b, *, east="0", backend="auto"):
    """Return both computed NOR inputs, the output and regenerated inputs."""
    if not all(v in (0, 1) for v in (a, c, b)):
        raise ValueError("three binary operands required")
    left = "".join(str(bit(92 - i)) for i in range(143))
    row = Row(f"01{int(a)}{int(c)}{int(b)}", -2, left, east)
    _, data = sample(row, [(1, 0, 2), (2, 0, 1), (26, -13, 3)], backend)
    v = a & (c | b)
    expected = [f"{1-(a|c)}{a^(c|b)}", str(v), f"{1-v}{v}{1-v}"]
    if data != expected:
        raise AssertionError((data, expected))
    check(row, 2, 0, 1, v, 24, backend=backend)
    return tuple(data)


def switched(word, edited, contact, *, rounds=32, backend="auto"):
    """Veto one B result on the actual Bridge movie by one raw-cell edit.

    Query the entire incoming triple before the veto. Check all four
    sockets for each subsequent round, without any further changes.
    """
    if contact < 0 or rounds <= 0:
        raise ValueError("nonnegative contact and positive rounds required")
    row = bridge(word)
    flips = [CONTACT] if edited else []
    t = FIRST + 26 * contact
    i = 5 - 13 * contact
    q = 1 ^ int(word[1]) ^ edited ^ (contact % 2)
    flips.append((t, i + 2))
    queries = [(t, i, 3), (t + 1, i, 2)]
    expected = [f"{q}{1-q}{q}", "01"]
    for n in range(rounds):
        v = n % 2
        j = i - 13 * n
        u = t + 26 * n
        queries.extend([(u + 2, j - 4, 5), (u + 6, j - 6, 5),
                        (u + 9, j - 7, 5), (u + 27, j - 16, 5)])
        expected.extend([f"1110{v}", f"1100{1-v}", f"1110{1-v}", f"0110{v}"])
    mode, data = sample(row, queries, backend, flips=flips)
    if data != expected:
        n = next(k for k in range(len(data)) if data[k] != expected[k])
        raise AssertionError((queries[n], data[n], expected[n]))
    return mode, data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for values in product((0, 1), repeat=4):
        print(values, stationary(*values, backend=args.backend))
    for values in product((0, 1), repeat=3):
        print(values, pins(*values, backend=args.backend))
    if args.full:
        for word, edited, m in product(("10", "01"), (0, 1), (0, 7)):
            mode, data = switched(word, edited, m, backend=args.backend)
            print(mode, word, edited, m, data[:6], data[-1], flush=True)
