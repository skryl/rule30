"""Infer a bounded address and phase from two traces of a live Rivet clock.

This is an external diagnostic. It assumes a live receiver and an upper
bound on the unknown address. The actual Rivet alarm uses neither.
"""
from argparse import ArgumentParser
from collections import deque

from research.compass_bell_seven_sound.rivet_free.compass_bell_aperture_seven_sound_rivet_free import MUTE, bits, board
from research.compass_bell_seven_sound.rivet_loop.compass_bell_aperture_seven_sound_rivet_loop import board as loop
from research.general.orbits.orbits import sample


def locate(readings):
    if len(readings) < 6515 or any(w not in ("00", "01", "10", "11") for w in readings):
        raise ValueError("need at least 6515 chronological two-cell samples")
    c, r = (int("".join(w[i] for w in reversed(readings)), 2) for i in range(2))
    memory = deque(maxlen=2444)
    answer = None
    for d in range(len(readings)-25):
        if d >= 6489:
            diff = (c ^ memory[0]) & ((1 << 26)-1)
            if diff:
                answer = d-6489, diff
        memory.append(c)
        # The low 26 bits remain valid. Each step uses one more sample.
        c, r = (c >> 1) ^ (c | r), c
    if answer is None or answer[1].bit_count() != 1:
        raise ValueError("samples do not have a live clock signature")
    return answer[0], (16-answer[1].bit_length()) % 26


def observe(address, start, limit, *, mute=False, backend="auto"):
    if not 0 <= address <= limit or start < 0:
        raise ValueError("need 0 <= address <= limit and a nonnegative start tick")
    seed = board(bits(MUTE, 168)) if mute else loop("")
    engine, readings = sample(seed, ((start+t, address, 2) for t in range(limit+6515)), backend)
    return engine, locate(readings)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("address", type=int)
    args.add_argument("start", type=int)
    args.add_argument("limit", type=int)
    args.add_argument("--mute", action="store_true")
    print(observe(**vars(args.parse_args())))
