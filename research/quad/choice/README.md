# A selected write chooses the next address and delay

An ordinary Rule 30 orbit can repeatedly select a cell, complement it,
produce a neighbouring response, restore the pair, and use the result to
control **both the next address and the next addition to a timing
register**. At a later station the register can require arbitrarily many
tests of the same pair before a write. All later instructions wait intact.

Two literal input bits and an initial selector suffice to demonstrate
unbounded growth in either direction under a signed timing convention.
The selector reads one of the bits. With no finite routing program,
changing that bit alone reverses the drift of the register. Both runs
use both addresses infinitely often.

The control still follows a stream of unary Boolean functions. At the
end of the finite program the stream is periodic. The register affects
the **time** of a write. Its sign or zero test has yet to select between
two different subsequent programs while retaining an unbounded value.
The addressed pair moves to a fresh station after each active operation.
There is no general reread of earlier stations or universality proof.

## Replay

```sh
python3 -m research quad_choice --pair 10 --q 0
python3 -m research quad_choice --pair 00 --q 0
python3 -m research quad_choice --pair 10 --q 0 --flip 2 undo
python3 -m research quad_choice 00 00 01 10 11 --q 1 --steps 5 --flip 2 early1
```

The first two seeds differ at cell −65 only. The table lists the
launch times of the repeating groups of three stations.

| Initial pair | Selected bit | First group | Second group | Third group | Ticks per group |
| --- | --- | --- | --- | --- | --- |
| 10 | 1 | 5,020 | 26,330 | 47,640 | 21,310 |
| 00 | 0 | 4,974 | 26,330 | 47,686 | 21,356 |

The last two commands run **separate diagnostic orbits** with one
intervention each. The replay checks actual Rule 30 cells along the
whole computation, including the waiting stations when they activate.

## Physical invariant

Ray j at tick t means the ordinary cell at j+t. The input selector q
chooses between cells −65 and −18. The selected bit v appears at
ray −2748 at tick 2,114. The first station starts at ray −6513 at
tick 4974 + 46v with command Q = NOT v. The initial patch can include
any finite list of routing pairs. All programs use the same absolute
left background of period 639,354 and a blank right background.

Take the first station launch as relative time zero. Station i starts
at ray j = −6513 − 9266i. Its routing pair d implements the unary
function d[Q]. The four pairs 00, 01, 10 and 11 implement zero,
identity, negation and one. The two entries are visible at rays j−484
and j−485. Other cells differ between instruction encodings too.

```text
Q[0]   = NOT v                 N[0]   = 0
p      = d[i][Q[i]]            T[i]   = 7088i + 46 N[i]
Q[i+1] = p                     N[i+1] = N[i] + (1 − p)
```

At tick T[i] the marker carrying Q[i] meets the routing pair.
After 2,114 ticks the marker carrying p reaches the memory at
k = j−2753. This [two-entry lookup](../table/README.md) has literal
operands 1 and 0 at k−65 and k−18. The answer 1−p appears on
ray k−2748 after a further 2,114 ticks. A 3,760-ray transfer takes
2,860 + 46(1−p) ticks and emits the next command p. The entire
remaining program has the correct phase at that instant.

### Testing and restoring the pair

The countdown at station i samples the same rays at times

```text
t = 7088i + 2114 + 46m       0 ≤ m ≤ N[i]
```

Let z equal 1 when m = N[i]. The physical pair C,D at k−41 and
k−29 starts each test at 1,0. The selected member is C for p = 0
and D for p = 1.

| Sample | Waiting | Active, p = 0 | Active, p = 1 |
| --- | --- | --- | --- |
| k−3 at t+3 | 1 | 0 | 0 |
| k−3 at t+10 | 0 | 1 | 1 |
| C,D at t+34 | 10 | 00 | 11 |
| One ray below selected member at t+35 | 0 | 1 | 1 |
| C,D at t+41 | 10 | 10 | 10 |

On every positive countdown test, the memory, transfer and remaining
program return to their starting phases at t+46. At zero, exactly the
selected member changes at the write sample. Its value p determines the
next command. Its complement is the added delay unit. The table asserts
values at the specified times only. The cells oscillate between samples.

Grouping two stations gives a signed register L[i] = N[2i] − i.
Commands 00 add one, 11 subtract one, and the two mixed pairs leave
L unchanged. When L is nonnegative, ray k−3 of station 2i at time
14222i + 2124 directly tests L = 0. For negative L the marker has
already arrived and there is no such guarantee.

In the repeating tail the instructions at stations 3m, 3m+1 and
3m+2 are negation, identity and negation. Starting at the first
group with command Q, the command returns after every three steps,
with N[3m] equal to m for Q = 0 and 2m for Q = 1. Hence L[3m]
is −m or +m. For every bound, one ordinary seed reaches a station
with more than that many waits before the active test.

### Causal checks

Each experiment changes exactly one cell. None is needed for ordinary
execution.

* At the active sample t+34, undo only the selected change to C or D.
  The response at t+35 disappears. The bit written at t+2114 reverses,
  exchanging the short and long transfers and reversing the next
  command. At the last station of any repeating group this reverses
  the subsequent drift indefinitely.
* At **any** waiting test, flip ray k−3 at t+3 or t+10. This causes
  an early write of 00 or 11 respectively at t+34. The transfer
  launches the remaining program with command 0 or 1. These tests
  guarantee the early write and the continuation. They make no
  restoration claim at t+41 for the modified orbit.
* At active arrival, replace either of the literal lookup operands, or
  change just the later written bit. The transfer obeys the resulting
  value while retaining the waiting program.

## Verification

```sh
lake build Rule30.Quad.GliderChoiceDrift
python3 -m research quad_choice --check
python3 -m unittest discover -s tests -p test_quad_choice.py
```

[The replay](quad_choice.py) constructs the initial row from temporal
paths and uses the native light-cone runner. [The tests](../../../tests/python/quad/test_quad_choice.py)
also run the Python reference implementation. Lean checks the finite
crossings in the kernel and proves the infinite conclusions by induction.
The main results in `Rule30.Quad.Glider.Choice` are as follows.

* [Machine.step and Read.advance](../../../Rule30/Quad/GliderChoiceStages.lean)
  establish the physical handoffs.
* [Probe.selected](../../../Rule30/Quad/GliderChoiceProbe.lean) and
  [Machine.pending, Machine.run and Machine.visit](../../../Rule30/Quad/GliderChoiceRun.lean)
  give the sampled writes and the whole program invariant.
* [Machine.feedback and Machine.compare](../../../Rule30/Quad/GliderChoiceFeedback.lean)
  give the recurrence from literal cells and the signed zero test.
  [Read.chooseTime](../../../Rule30/Quad/GliderChoiceUndo.lean) and
  [Idle.release](../../../Rule30/Quad/GliderChoiceRelease.lean) prove the two
  single-cell interventions.
* [initial, independent and tails](../../../Rule30/Quad/GliderChoiceSeed.lean)
  give the encoding. [selectedRate, Machine.forever, Machine.sweep,
  Read.drift and unbounded](../../../Rule30/Quad/GliderChoiceDrift.lean) prove
  the two growth rates and arbitrarily long countdowns on one seed.
