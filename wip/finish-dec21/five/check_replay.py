"""Replay the six-site first-arrival examples on the phase-shifted literal board."""

from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_tally as tally
from research.general.orbits.orbits import EXE, first
from research.general.rule30.rule30 import Row


def fields(tiles):
    return "".join(tally.weight.finger.PHASE[int(c)] for c in tiles)


LINK = fields("0001011")
WEST = fields("00020020212")
OFFSETS = ((114, 165, 195, 231, 261, 298), (87, 117, 191, 233, 262, 306))


def install(program, values):
    """Assemble the row using only constants and copies of input bits."""
    *ops, terminal = program.opcodes(values)
    if terminal != "?" or len(WEST) != 240 or len(LINK) != 116:
        raise ValueError("unexpected tally or phase convention")
    fee = sum(tally.weight.TABLE[op][1] for op in ops)
    pad = 5 * (1 + fee) % 12
    tape = tally.weight.finger.START + "".join(map(tally.weight.block, ops)) + LINK * pad
    row = Row(tape[::-1], 1 - len(tape), left=WEST)
    return row, -len(tape) - 48, 1 + fee + 7 * pad


def check(program, values, score):
    row, site, base = install(program, values)
    # Choose the observation horizon before using the expected answer.
    horizon = 240 * ((base + program.capacity) // 6) + 306 - 2
    backend, hit = first(row, "111101", horizon, site=site)
    q, r = divmod(base + score, 6)
    expected = 240 * q + OFFSETS[q % 2][r] - 2
    if base % 12 or hit != expected:
        raise AssertionError((values, score, site, hit, expected))
    print(backend, "score", score, "site", site, "first hit", hit, flush=True)
    return site, hit


def main():
    if not EXE.is_file():
        raise SystemExit("Run make orbit_fast before this check")
    # These constant programs exercise all twelve offsets with short trajectories.
    for score in range(12):
        check(tally.compile_terms((("1", score),)), {}, score)
    # Now hold the program, detector and horizon fixed while changing only input pins.
    program = tally.compile_terms((("~x", 5), ("~y", 6)))
    reports = [check(program, dict(x=x, y=y), 5 * (1-x) + 6 * (1-y))
               for x, y in product((0, 1), repeat=2)]
    if len({site for site, _ in reports}) != 1 or len({hit for _, hit in reports}) != 4:
        raise AssertionError(reports)


if __name__ == "__main__":
    main()
