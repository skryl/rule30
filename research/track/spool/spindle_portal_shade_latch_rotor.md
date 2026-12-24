# Eight writable states on nine rays

A single Rule 30 orbit first counts the high bits of a data field, saturating
at three. A separate Boolean flag gives eight possible results. Any function
on these eight states can be applied repeatedly. The output can control a
counter on periodic stock or reach a stationary detector.

The [one-cell NAND replay](spindle_portal_shade_latch_rotor_nand.md)
tests whether a generated bit can take a second input, return in the
same format and choose the next counter load.

## Reproduce the runs

```sh
make orbit_fast hidden_tile_pin
python -m research.track.spool.spindle_portal_shade_latch_rotor_control 110 1 35476102 54241203 20561473
python -m research.track.spool.spindle_portal_shade_latch_rotor_drive 110 1 35476102 0x04 8 --tables
python -m research.track.spool.spindle_portal_shade_latch_rotor_alarm '' 0 35476102 0x80 --tables
python -m unittest discover -s tests/python/track -p 'test_track_spool_spindle_portal_shade_latch_rotor*.py'
```

The first run visits 7, 2, 2, 5. In the second run the table sends 7 to
2, the predicate selects state 2 and the counter grows. The third run uses
empty data and tests whether the result is 7. Changing its flag to 1 leaves
the detector silent. The native replay can check only through its stated
cutoff.

## Input and register

Ray `n` at tick `t` is the physical site `t−n`. For a data field of length
`m`, each data bit selects its own 713-ray record, beginning at ray 22.
The suffix for the requested sequence of gates depends on the flag, the
field length and the program. Preparing it never requires the count. The
first register appears at tick `203 + 495m`, beginning at ray `281 + 713m`.

| Flag | No high bits | One | Two | At least three |
|---|---:|---:|---:|---:|
| 0 | 3 | 1 | 2 | 4 |
| 1 | 0 | 6 | 7 | 5 |

A second [loader](spindle_portal_shade_latch_rotor_bits.py) takes three
independent positive operands. Starting at ray 2, lay down
`1zxzzxxyy1xx001000100` in increasing ray order. At tick 6 the frame
at ray 14 has value `(x + 2y + 4z − 1) mod 8`. The outgoing trits
are always `020122`. One fixed A command brings the value to
`x + 2y + 4z` at tick 8, ray 17. The entire continuation is independent
of the operands, including the three rays used to initialize A.

```sh
python -m research.track.spool.spindle_portal_shade_latch_rotor_bits 1 0 1 APQTR
```

Read nine consecutive rays in increasing order, with the first ray the low
bit. The words for labels 0 through 7 are
`93, 461, 115, 476, 95, 460, 113, 477`. These are actual cells of the
run. Every gate restores the full nine-ray word and its prepared
continuation.

| Gate | Output on 0 through 7 | Rays | Ticks |
|---|---|---:|---:|
| A | 12345670 | 3 | 2 |
| P | 25076341 | 60 | 41 |
| Q | 20756413 | 129 | 87 |
| T | 23146570 | 135 | 91 |
| R | 76307254 | 102 | 70 |

A and P preserve the partition by parity up to exchanging its two parts.
Q and T break this restriction. R identifies 0 and 4 while keeping the
remaining images distinct. The [compiler](spindle_portal_shade_latch_rotor_control.py)
uses these gates to realize identity, every swap and every single directed
merge with the same cost of 549 rays and 372 ticks. Eight slots implement
any requested table. For example `35476102` sends 0 to 3 and 7 to 2.
A sequence of `N` tables on the finite blank-ended board fits in
`290 + 713m + 4392N` rays. The last frame appears at
`203 + 495m + 2976N` ticks.

The input projection covers the field and flag. An arbitrary choice
between two command tables need not change only its own initial cells.
The inverse preparation can involve the rest of the command sequence.
These maps are a programmable finite register. They do not give
space-unbounded computation.

## A positive selector and a recurring controlled complement

The four odd labels have a direct two-bit format,
`460 + a + 16b`. A six-ray word 46 consumes four ticks and replaces
`a` by `a XOR (NOT b)`. P sends `(a,b)` to `(b,NOT a)`.
Both commands preserve the odd format.

The [selector](spindle_portal_shade_latch_rotor_odd.py) takes two such
bits and five positive copies of a third pin `c`. The whole patch has
60 rays, with a blank eastern exterior and a western period of
`1111111100010101` in increasing ray order. Only sites −2 and −6 and
the five sites −12, −14, −16, −19, −23 vary. The 22-ray selector word
is `0x31a0c4 + 0x112a c`. Fifteen ticks later the two bits are
`X = a XOR c` and `Y = b XOR c`. The outgoing trace is identical
for all eight cases, so any eight-state table program can follow.

On the periodic continuation the generated value of Y controls every
later update `X ← X XOR (NOT Y)`. At tick `15 + 4k`, sites
`−9 − 2k` and `−13 − 2k` give the current X and Y. The initial
western period has become a local repeating `0111` supply at the
first visit. The feedback keeps two bits alive indefinitely and has
no unbounded writable store.

```sh
python -m research.track.spool.spindle_portal_shade_latch_rotor_odd 0 1 1 8
```

## From a table result to an action

For mask `M`, the [decision adapter](spindle_portal_shade_latch_rotor_decision.py)
produces bit `M[q]` of the final label `q`. A selectable terminal plate
and short gate prefix cover all 256 subsets. At a register cut `(t,n)`
the actual Boolean occupies ray `n+167` at tick `t+112`.

The [drive](spindle_portal_shade_latch_rotor_drive.py) adds whole
eight-step turns before the adapter to restore clock phase. Let `(t,n)`
be that padded cut. The bit becomes a speed marker at
`(T,D) = (t+116,n+187)`. A fixed 713-ray western period starts by
`D + 713 ceil(T/120)`. After any `k` further records the count at
`(T+495k,D+713k)` is `k` if the marker was high and zero otherwise.
Choosing how many visits to observe never changes the initial row.
Reading that count requires an external moving diagnostic.

The [alarm board](spindle_portal_shade_latch_rotor_alarm.py) instead
feeds the complemented predicate to the speed marker and adds a closing
patch. Its fixed test is eight successive samples `01101101` at site −6.
The closing patch is chosen from the dimensions of the computation.
This answers a prescribed finite program. A general autonomous halt
signal for an unbounded program remains open.

Each optional `--flip` creates a separate intervention run. For example,
adding `--flip 1 1` to the control run above changes its later labels to
0 and 2. The ordinary constructions never edit the orbit.

## Two positive streams between two eight-state programs

The first program's predicate initializes the live carry of a binary
adder. Alternatively, it selects A or C as the starting state of a
[three-state controller](../../bobbin/relay/TWIN_QUARTET.md). Both
programs have independent positive input pairs at every step. The
second eight-state processor receives the generated score plus one
if the terminal state is C. On the adder this is the number of ones in
the entire sum, including the final carry. Only the second processor's
read saturates this number at three. Its predicate controls every
subsequent increment on the fixed periodic exterior.

The examples below use the accelerated inverse scan and one orbit
replay. The two strings after the first mask give the operand bits in
chronological order. The first example adds 3 and 1 with incoming
carry 1. Its two low sum bits are 10 in chronological order, the final
carry is 1, and the count read by the second register is 2. The second
example keeps the generated state C and increments its count. The
register's entry is 7 and the two subsequent commands produce 0 and 2.

```sh
make preload_fast orbit_fast
python -m research.track.spool.spindle_portal_shade_latch_rotor_circuit 0 0 0 '' 1 11 10 0 A 0xff
python -m research.track.spool.spindle_portal_shade_latch_rotor_circuit 1 0 1 '' 0x20 0 1 1 TP 0x55 --rules 301442045132
```

The score and sum-bit samples use an external reader. All input
positions are fixed before execution. No sampled value is written
back into the orbit. The finite instruction fields still have a
prescribed length.

## Lean proof map

All modules use the prefix `Rule30.TrackSpoolSpindlePortalShadeLatchRotor`.

| Module endings | What is checked |
|---|---|
| [Stock](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorStock.lean), [Orbit](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorOrbit.lean) | Finite input row, single-bit dependence and each nine-ray frame |
| [Bits](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorBits.lean) | Positive loader, exact binary value and arbitrary table sequence |
| Circuit, CircuitWiring, CircuitCycle | Two positive input streams, computed count transfer, common exteriors and autonomous updates |
| Odd, OddWall, OddChoice, OddExterior | Conditional complement, positive selector, exact 16-ray exterior and every later update |
| [Cross](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorCross.lean), [Slots](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorSlots.lean) | Physical gate checks, equal sizes, all swaps and directed merges |
| [Compile](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorCompile.lean), [Machine](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMachine.lean), [Change](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorChange.lean) | Every finite sequence of maps and the distinct one-cell trial |
| [Gate](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorGate.lean), [Decision](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorDecision.lean), [Return](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorReturn.lean) | Every Boolean predicate, literal marker and next arithmetic operation |
| [Drive](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorDrive.lean), [DriveEdit](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorDriveEdit.lean) | Periodic supply, all further counts and the effect of toggling the decision |
| [Alarm](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorAlarm.lean) | Fixed exteriors, stationary affirmative report and all-time silence in the negative case |
