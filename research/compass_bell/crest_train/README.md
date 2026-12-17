# Bounded command times with genuine generated heads

**Train removes Swap's unbounded step duration.** Every binary
source command takes between one and 1020 ordinary Rule 30 ticks.
The same 36-phase Grid table runs throughout. Its source tape
starts with a new prefix of 2^h copies of the existing P symbol.
The prefix keeps writing and doubles every pass by the same
Thue–Morse substitution as the original tail.

Import `Rule30.CompassBellCrestTrainStream`. The main namespace is
`Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train`.

## Clock and detector

The prefix before pass i has 2^(h+i) symbols. Write

    S(i) = 2·(3^(h−i) + 2·2^h + 2^i + 2^(h+i))
    J(i) = sum of S(k) for 0 ≤ k < i
    L = J(h)+1
    R = 540·4^h+208

The Turn packet program has L gates, with the same raw digit
operations as [Swap](../crest_swap/README.md). The intervening
copies only relay the live bit. The extra prefix leaves the
three original source projections unchanged. Neither installation
nor the passive command clock evaluates an intermediate bit.

The stationary 193-site detector fires once at T if m < n,
and never otherwise. The exact sizes are

    T = 78·L + 68·R + 80
    patch length = 282·R + 371·L + 580 + 2·|input|.

Both tails are fixed. The larger receiver distance R and the
generated prefix pay for the bounded durations. The patch now
scales as 4^h while the source input grows as 3^h. The theorem
`enough` verifies the guard bound 86·L+80 ≤ R.

Final pass h begins at command A = 18·J(h). The final candidate
is at F = A + 36·4^h + 15. Command zero starts at tick zero.
For 0 < j ≤ A, write j = 18s + r. Its tick is 78s plus 18,
21 or 50 for r = 0, 1 or 2, and 75+r otherwise. From command
A+1 on, each command takes 1020 ticks. The first command at
this slower rate starts at 78·J(h)+21. The theorems `bounded`
and `terminal` prove that no transition takes longer and command
F starts at exactly T−1. All durations through the first command
of the last pass are at most 29. The clock is a passive relation.
The detector simply checks every tick, with no enabling time.

## What an earlier head does

Each preterminal source answer from [Borrow](../crest_borrow/README.md)
still occurs as a literal generated head, now after the longer
prefix. Its command is j = 18s + 3, and it occurs at tick 78(s+1).
Its single physical site is

    10·R + 59·(L+1) − 59·(s+1).

`sampled` and `control` identify the head and the effect on the
full stationary alarm of separately forcing that site to either
value. `continuous`, `laterHead` and `sameReport` retain Swap's
substitution of an earlier calculation. In the ordinary runs
`displayed` and `commonVisit` realize arbitrary words of these
heads on a shared calendar for each length. `init` and
`functional` give a single-valued simulation through first mark.
`head` uses a fixed window for all visits to the marked phase.
At the final candidate, cell −1 holds the literal head and controls
the detector on the next tick.

The class remains a restricted source language with the final
candidate time prescribed by height. The new prefix is active
during and beyond the decision. Its length is supplied in the
input. No single-cell edits are part of the ordinary simulation.

## Replay

    python -m unittest tests.python.compass_bell.test_compass_bell_crest_train
    python -m research compass_bell_crest_train 2 0 0 --swap 1 0 1
    python -m research compass_bell_crest_train 2 0 1 --swap 1 0 0

These replays use the compiled exact orbit tools. They compare
the literal binary head traces with physical samples. A 64-site
prefix excludes full earlier reports, and all 193 detector bits
are checked at T. Each swap is an independent diagnostic run.
