# Testing an unbounded initial register at fixed sites

The [four-state controller and growing register](../four_counter/README.md)
can run with a period-seven left background. A single stationary
test of **sites 0 through 6** then reports exactly when the initial
register Y is positive, starting at X = 1. The observer can be left
on at every tick, including tick zero. It has no input other than
those seven bits.

The test reads the bits in increasing site order. It reports on
any word outside this list.

    0010010   0111110   0100000   0110001
    0101011   1101010   0001010   1011010

This is a fixed local predicate. It accepts eight words as silent
and reports on the other 120. A single forbidden word would be a
stronger detector specification.

## What changes when Y changes?

| Initial Y, with X = 1 | First report | Observed word |
| ---: | ---: | --- |
| 0 | Never | Only the eight words above |
| 1 | 0 | `0010110` |
| 4 | 2 | `1100000` |
| 8 | 6 | `1001010` |
| 12 | 2 | `1100000` |
| 16 | 9 | `1111110` |
| 32 | 11 | `1110001` |
| 64 | 12 | `1101011` |

The finite times and words here come from ordinary orbit replays.
The never case, the general law below and unbounded first-report
times are mathematical proofs in Lean.

When Y is a multiple of four, the controller begins with the
same four bits and program as in the zero case. Its entire future
on all nonnegative moving rays agrees with the zero case.
Nevertheless, if Y is positive a difference reaches stationary
site zero. At that first report **site zero changes and every site
strictly to its right still agrees with the zero run**.

The test concerns the **initial** Y. In the run from (1,0) the
counter keeps growing while the test stays silent forever.
A fresh test at a later return would need a translated observation
window. The circuit has no proved way to use these reports for
unbounded conditional decrements or an autonomous program branch.

## Construction

1. Use the same 54-cell seed for key `4111`, DBAC = 1000.
   Keep the right exterior zero. Put `0110010` repeatedly on
   sites −1, −2, −3, … in that outward order.
2. Encode a pair by moving forward to its
   [rank](../four_counter/README.md#encoding) in 512-tick rounds
   and translating left by the elapsed ticks T. The new patch
   occupies −T through 53. The two exteriors are unchanged when
   indexed outward from that patch. The binary input encoding
   is effective. Its preparation cost and patch length depend
   on the register value.
3. Run ordinary Rule 30. The same whole-row identity and arithmetic
   hold at every controller step. A fixed set of w additional
   negative rays suffices to reconstruct Y modulo 4 × 2^w at
   any return. Their calibration uses this new base orbit.
   The stationary test uses none of that calibration.

The initial sites 0 through 8 are a zero followed by the eight
low bits of 82 in increasing bit order. The controller thus supplies
the locking prefix of the [watched word machine](../../general/watched/README.md)
at the same physical sites. In the zero run the lock persists.
Checking the allowed lock states and all four ticks of each pass
restricts the seven-site window to the eight words above. On every
one, with b(j) the bit at site j,

    b(0) = (b(1) XOR b(2)) AND b(3) AND NOT b(6).

Thus flipping bit zero alone violates the predicate for every
possible phase. If Y modulo 4 is nonzero the controller's initial
word already violates it at tick zero.

## Why delays can grow without bound

Write a positive multiple of four uniquely as

    Y = 4 × 2^i × (2m + 1).

Then the first report occurs at a time L(i), independent of m.
The sequence of delays is strictly increasing, with L(i) > i.

A group of 16 rounds lasts 8,192 ticks. Relative to the advancing
controller, let −L(i) be the rightmost change from the base row
after 2^i groups. A change must exist. The far left wall repeats
in physical space every four ticks. The moving frame has shifted
it by 8192 × 2^i positions, congruent to 1, 2 or 4 modulo seven.
The controller and everything to its right have returned exactly.

A rightmost change persists on the same moving ray. Doubling the
number of groups cancels that bit and pushes the next change farther
left. Every odd multiple preserves the rightmost change. In the
installed row for Y the change therefore starts at −L(i). Rule 30
carries it one site right per tick. It reaches site zero at tick
L(i). All earlier comparisons on sites 0 through 6 are identical
to the silent run, and the Boolean identity fails at that tick.

## Checks

```sh
make orbit_fast
python3 -m research compass_four_alarm 8
python3 -m research compass_four_alarm 0
python3 -m unittest discover -s tests -p test_compass_four_alarm.py
lake build Rule30.CompassFourEncoding
```

The Python program installs a full patch by native orbit replay.
It samples the seven stationary sites at every simulated tick while
reading the growing register on the moving rays each round.

Lean names are relative to
`Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall`.

| Source | Result |
| --- | --- |
| [CompassFourWall](../../../Rule30/CompassFourWall.lean) | `locked`, `ready`, `stable` and `changed` connect the two physical circuits and certify a discrepancy after every power-of-two group count. |
| [CompassFourWallMemory](../../../Rule30/CompassFourWallMemory.lean) | `fresh`, `carry`, `odd` and `decode` prove the storage addresses, rightmost changes and high register decoding. |
| [CompassFourWallRead](../../../Rule30/CompassFourWallRead.lean) | `exterior`, `forever`, `recover`, `group.input` and `group.edge` relate the initial row and all controller returns to the registers. |
| [CompassFourWallGuard](../../../Rule30/CompassFourWallGuard.lean) | `silent`, `valid.predict`, `valid.start` and `crossing` establish continuous observation of a protected window. |
| [CompassFourAlarm](../../../Rule30/CompassFourAlarm.lean) | `group.first`, `detects`, `nonzero`, `unbounded` and `revisit` prove first report, exact detection and the roles of stationary and translated observers. |
| [CompassFourEncoding](../../../Rule30/CompassFourEncoding.lean) | `encoded`, `executes` and `test` use the project's `Encoding` type with fixed exteriors and a binary input. |
