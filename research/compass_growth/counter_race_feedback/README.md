# A second counter test on a surviving equality marker

A comparison of X with a finite table parameter P leaves the actual
[collision marker](../counter_race_cancel/README.md) in place when
X = P. A separate signal from Y reaches that marker. Either the joint
contact fires the stationary detector or it returns to the same marker
invariant and enters unbounded alternating transfers.

Both isolated components are permanently quiet. The joint verdict is a
property of one unedited orbit. All counters in this construction are
ordinary natural numbers.

## Program and detector

For any fixed P, the table has P+32 labels.

1. Perform successive DEC X instructions at labels 0 through P. A zero
   before P or a nonzero at P halts. Zero at P enters the first DEC Y.
2. Cycle through thirteen DEC Y instructions. Every nonzero exit advances
   one label modulo 13. The zero exit halts at 0, 1, 3, 5, 9 or 10.
3. The other zero exits perform INC X and start alternating transfers at
   (1, 0), with a growing total. These trajectories never halt.

The same four cells at sites −2 through 1 are observed at every tick.
The detector reads `0011`. Write

```text
C(i)   = 286(i+1)+3
A(P,i) = C(P)+135+11i
T(P,i) = A(P,i)+11
```

| Input | First detector hit |
|---|---|
| X < P | C(X)+23 |
| X > P | C(P)+34 |
| X = P, Y mod 13 in {0,1,3,5,9,10} | A(P,Y)+20 |
| X = P, all other Y | Never |

The Lean proof gives a positive physical delay for each individual
instruction. It excludes every early detector hit and proves permanent
silence for every infinite source run. The replay checks a requested
finite number of growth legs.

## Disjoint inputs

The nonnegative sites hold the ordinary incoming wave for X, with a
blank right exterior. The negative sites depend only on P and Y. The
left exterior has period 143. A sufficient patch starts at
`6−143·(64(P+1)+34+3Y)`.

First construct an isolated Y probe against the periodic wall. At initial
site `5−A(P,Y)` invert the wall. Immediately to its left put a literal
zero. On every tick the leading difference advances by one site. The
trailing bit therefore evolves by XOR with a known periodic sequence.
The period-143 potential in `Feedback.integrated` sums this sequence.
The bit at site 4 at contact equals the table flag for Y mod 13.

The lower continuation of the probe is generated backwards from a
fixed pad at T. Each inverse step needs only the two earlier boundary
values of the isolated probe. It never queries either terminal value.
At C(P), splice this isolated lower half below the ordinary P field,
then pull it back to tick zero using the P field alone. No X field or
source trace is used in this construction. The two temporal-column
inverses in the replay compute the same pullbacks.

## What the CA writes

At C(i), site 13 is the X zero test. A change at site 6 sets site 7
one tick later to the chosen value. The latter is the table boundary
test i = P. Exactly one true bit reports a mismatch. Both bits true
install the equality marker above the approaching Y probe. In the
ordinary equal case the triple at 8 through 10 reads `000` on each
visit C(P)+7+11k before the second contact.

At A(P,i) the next tick writes a zero flag and a control flag in
complemented form. At each such visit, the actual inputs and writes
are as follows.

| Condition | Sites 4 through 7 | Next sites 5 and 6 |
|---|---|---|
| Y still positive | `0001` | `01` |
| Y zero, halt | `1101` | `00` |
| Y zero, continue | `0101` | `10` |

The marker supplies the upper argument of this contact. An 11-step
certificate closes for every allowed 9-bit word at sites 6 through 14
and both choices of each new upper bit. At T, the quiet branch restores
the phase-six marker invariant. The hot branch sets sites 6 and 7 to
`10` with a periodic half-line below them, forcing a first alarm nine
ticks later even with an arbitrary upper continuation.

There are also two diagnostic single-cell edits at the hot contact.
Clearing site 4 advances the first hit from +20 to +17. Clearing site 5
prevents all hits through +20. This latter guarantee is finite. A later
hit is possible. These diagnostics are separate from the simulation.

## Verification

Import `Rule30.CompassGrowthCounterRaceFeedbackIntervene`. In namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback`,
the following theorems cover the main claims.

| Theorems | Scope |
|---|---|
| `encoded`, `splitFields` | Finite patch with opposite input halves |
| `integrated`, `read`, `complete` | Literal transport and inverse continuation |
| `alone`, `jointly` | Permanent silence in isolation and the joint flag |
| `compareRead`, `raw`, `chooseX`, `chooseY` | Local writes implement the ordinary instructions |
| `missLow`, `missHigh`, `hot`, `cold` | Exact first hits or permanent silence |
| `renewed`, `enter` | Return to the marker and growth without a reset |
| `simulation`, `correct`, `sourceHalts` | Instruction simulation and halting equivalence |
| `causal` | Two one-site interventions on every hot contact |

```sh
lake build Rule30.CompassGrowthCounterRaceFeedbackIntervene
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_feedback.py'
python3 -m research compass_growth_counter_race_feedback 1 1 3
python3 -m research compass_growth_counter_race_feedback 1 1 3 --alone
python3 -m research compass_growth_counter_race_feedback 1 1 3 --flip 4
python3 -m research compass_growth_counter_race_feedback 1 1 3 --flip 5
python3 -m research compass_growth_counter_race_feedback 1 1 28 --legs 2
```

## Limits

P belongs to the finite program. The comparison against P and the
thirteen-way drain give a restricted decidable family. This construction
has one downstream conditional contact after equality. The unbounded
growth suffix still uses the moving observer of the earlier transfer
construction. No arbitrary program compiler or general repeated
feedback of newly computed counter values is established.
