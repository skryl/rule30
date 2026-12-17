# A physical command selects the next effective test

Read zero to visit the next command. Read one to skip a command.
The test for whether a command matters is physical. At tick t
toggle its single site in a separate copy, then compare one output
site nine ordinary ticks later. On an unmodified orbit the
effectiveness of each command is exactly a single generated bit.

The scan can follow **any nonempty cyclic word forever**. On a
separate finite installation the same gate sends the final result to
the stationary [Pivot](../crest_pivot/README.md) alarm. The cyclic
installation uses a moving observation. These tapes are read-only,
and the controller carries one bit.

## A nine-tick step

Use the two [Tempo](../crest_tempo/README.md) start words 636 and
892 at j, lowest cell first. They differ only at j+8. The instruction
is the 16-cell word 16527 or 49295 immediately to the west. These two
differ only at j−1. The words can have any higher continuation.

Let s and b denote the actual bits at j+8 and j−1. After nine ticks
the word starting at j−7 is the start word for NAND(s,b), placing
that output at j+1. The two low rays of the instruction have the same
history 0x33363 in all four cases. This allows the remaining tape to
pass through even if either operand is toggled in a diagnostic copy.

The output at j+1 changes under a toggle at j−1 if and only if
s is one. This is the definition of an effective test, denoted
`Stock.asked` in Lean. An effective zero makes the following command
effective. An effective one suppresses it. A suppressed command
restores an effective one no matter what was on its site.

## Cyclic tapes

Import `Rule30.CompassBellCrestTempoGateLoop` in the namespace
`Rule30.HiddenTile.Difference.Pivot.Tempo.Gate`. A cyclic tape w
starts at j = 0. At time 9n, j = −7n. The command site holds letter
n modulo the length of w. The actual Rule 30 cell at j+8 predicts
whether toggling that command changes the new control. This holds
at every step by `Stream.physical`.

At an effective test the next effective test is exactly 9 or 18 ticks
later according to that command. Flipping the literal reverses which
of those two times is next and preserves the remainder of the tape.
`Stream.Feed.choice` proves both exact next visits and `Feed.payload`
identifies the physical command at each destination. All the commands
are supplied in the initial row. Their effects and the positions of
the effective tests are computed during the orbit.

For k letters the first 16k western cells suffice to install one lap.
At time 9k the entire western supply has returned seven sites west
per letter. Left permutivity gives a finite recurrence with window
18k, so the left cutoff plus period is at most 16k + 2^(18k). Both
initial controls share this tail, which can depend on the cyclic word.
The east is blank. `Stream.tails` uses the general return theorem
from `Rule30.Crossing.Tail`.

For the one-letter cycle 1, `Stock.ordinary` supplies a direct
period-647 row with only 803 patch cells. At any effective test flip
that one command in a diagnostic copy. `Stock.effect` proves that
every later command has opposite effectiveness to that on the original
orbit. Neither the initial row nor its continuation needs a time limit.

## Finite tapes and stationary alarm

A finite word of length k starts at j = 964 + 107k with control one.
The fixed tails are the same for every tape. Its patch uses
26076 + 2863k cells, including the guard and receiver. The rule for
moving by one or two positions can land exactly on the end or
overshoot it. On an exact landing six zeros first occur at sites −14
through −9 at tick 6287 + 689k. An overshoot gives permanent silence.
`Gate.correct` covers every ordinary tick, starting at zero.

Changing the first letter alone toggles exactly one initial cell
at 963 + 107k. If the next n commands are ones, all n command sites
still hold ones on both runs, while every one has opposite effectiveness.
If these are all remaining commands, the stationary verdict reverses.
See `Gate.single`, `Gate.divergent` and `Gate.contrast`.
Changing a later letter in the installer can affect many initial
cells. The separate single-cell diagnostic at any command is valid by
`Gate.diagnostic` for both the literal and the generated control.

## Independent checks

    python -m research compass_bell_crest_tempo_gate 0101101
    python -m research compass_bell_crest_tempo_gate 0101101 --command 6
    python -m research compass_bell_crest_tempo_gate --steps 2000 --command 1420
    python -m research compass_bell_crest_tempo_gate 011010 --steps 2000
    python -m unittest discover -s tests -p test_compass_bell_crest_tempo_gate.py

The first finite scan overshoots. The altered scan first reports at
tick 11110. The third run checks the explicit 647-period stock and
a late intervention. The fourth reconstructs the exact finite light
cone of the cyclic tape by left permutivity, recording 1334 effective
tests. In this last replay the reported cell count describes the
sampled cone. The tests compare whole packets and registers,
diagnostics on both operands, stationary alarm histories and the
single changed cell in the finite installations.
