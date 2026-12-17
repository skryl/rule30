# Repeated counter division at a stationary Rule 30 detector

A single Rule 30 orbit now supports arbitrarily many returns to the
[same equality marker](../counter_race_feedback/README.md) before
the first alarm. The physical receiving window is at sites 4 through 7.
The detector watches for `0011` at sites −2 through 1 on every tick.
There is no cutoff or phase signal at the detector.

## Ordinary machine

Fix a natural number P. The P+36 finite labels use DEC X, DEC Y, INC X,
INC Y and halt. Both initial registers are arbitrary.

1. Compare X with P using P+1 successive DEC X instructions. An early
   zero or a positive final test halts. Equality leaves X empty.
2. If Y is empty at the beginning of a pass, increment X and enter the
   unbounded alternating transfer loop.
3. Otherwise drain Y into a thirteen-state cycle. For every thirteen
   successful decrements perform INC X. Upon Y zero, halt if the current
   residue is 1, 3, 7, 8, 11 or 12.
4. On the remaining residues, transfer X to Y with DEC X and INC Y.
   Repeat from step 2.

A full pass starting at (0,N) with N positive and a continuing residue
returns at (0,⌊N/13⌋). Thus X ≠ P or a base-13 digit of Y in the indicated
set is necessary and sufficient for halting. All other inputs run
forever. The Lean simulation relates each ordinary source instruction to
a positive interval of CA ticks, including all intermediate increments
and transfers. It excludes premature reports throughout each interval.

For example, with P = X = 1 and Y = 169 the successive beginning
amounts are 169, 13 and 1. The first alarm occurs at tick 5,625, after
232 source instructions.

| Contact tick | Counter reaching zero | Sites 4 through 7 | Effect |
|---|---|---|---|
| 2,591 | Y | `0101` | Transfer 13 back to Y |
| 4,736 | X | `0101` | Start next pass |
| 5,022 | Y | `0101` | Transfer 1 back to Y |
| 5,451 | X | `0101` | Start next pass |
| 5,605 | Y | `1101` | First alarm 20 ticks later |

Y = 338 gives seven quiet contacts and then unbounded growth. More
generally, for every k, Y = 13ᵏ reaches its first deciding digit after
exactly k complete division and refill passes. Y = 2·13ᵏ runs forever.
These claims hold with the same program and detector at every k.

## Encoding and the limit of this result

The nonnegative half of the initial row is solely a function of X. The
negative half is determined by P and the full list of numeral prefixes
of Y, including the empty prefix. The left exterior has fixed period
143 and the right exterior is blank. The encoder never checks whether
a digit should halt, never simulates the source and never discards
probes after a predicted report.

The input is **redundant**. For example, the durations for Y = 169
contain a drain of 169 and refill of 13, then a drain of 13 and refill
of 1, then a drain of 1 and refill of 0, then the empty-prefix drain.
The lengths of the later counts are already represented on the input
row. The restored marker is a real physical output of each surviving
contact. The proof does not derive a new independent countdown length
from the preceding increments alone. That writeback problem and a
general program compiler remain open. The growing suffix uses the
earlier moving observer.

## Physical proof

Write C(i) = 286(i+1)+3, A(i) = C(P)+135+11i, and T(i) = A(i)+11.
The first equality at C(P) supplies the stationary marker. At A(i)
the CA writes the complements of the zero and control flags at sites
6 and 5 on the next row. A positive sample reads `0001`; a zero reads
`0101` or `1101`. On zero, the control bit equals the transported
literal from the isolated lower probe. It is one for i modulo 13
in {0,1,3,5,9,10}.

Each drain starts at an index m congruent to 2 modulo 13, initially 2.
With N positive and Q = ⌊N/13⌋, the drain visits m through m+N. The
refill starts at r = m+13(Q+2) and visits r+13j for 0 ≤ j ≤ Q. Hence
the refill terminal is always quiet, while the drain terminal selects
the shifted residue test. The next origin is r+13Q+13. The empty
prefix has a single quiet drain visit. The replay schedules every
probe, including any unused suffix, before sampling the orbit.

The more general `Cascade` proof permits any finite list of terminal
indices. Each contact must be at least 45 ticks after the preceding
T, or after C(P) for the first contact. At T the next lower continuation
is spliced at site −40. Inverting the isolated lower history pulls this
splice back to the previous boundary. During the whole interval its
rightmost possible effect stays at or below −40. In particular the next
continuation cannot change an earlier hot alarm at A+20. On a cold
return, the marker mask is restored and the lower half equals the next
continuation exactly. This inductive argument needs no reset or edit.

### Single-site diagnostics

On a separate copy at any reached hot contact, clearing site 4 moves
the first hit from +20 to +17. Clearing site 5 prevents a hit through
+20. The latter comparison has a finite guarantee. After a cold
contact, the regenerated marker reads `000` at sites 8 through 10 at
relative tick +15. Changing only site 8 at that instant forces a first
hit 16 ticks later. All later probes remain in place for these tests.

## Verification

Import `Rule30.CompassGrowthCounterRaceDivisionMarker`. The namespace
prefix is `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade`.

| Declaration | Claim |
|---|---|
| `Ready.raw`, `Ready.tail`, `Ready.verdict` | Real writes, marker regeneration, arbitrary spaced lists |
| `encoded`, `splitFields`, `behavior` | Finite encoding and disjoint input halves |
| `Division.transfer`, `Division.divide` | Drain-to-refill and refill-to-next-pass handoffs |
| `Division.chooseDrain`, `Division.chooseRefill` | PC transitions from the two physical writes |
| `Division.simulation`, `Division.correct`, `Division.sourceHalts` | Ordinary source-step simulation and halting law |
| `Division.report`, `Division.unbounded` | Exact first-hit times and arbitrary pass counts |
| `Division.causal`, `Division.drained`, `Division.refilled` | Interventions with all future probes installed |

```sh
lake build Rule30.CompassGrowthCounterRaceDivisionMarker
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_division.py'
python3 -m research compass_growth_counter_race_division 1 1 169
python3 -m research compass_growth_counter_race_division 1 1 338 --legs 2
python3 -m research compass_growth_counter_race_division 1 1 169 --flip 4 4
python3 -m research compass_growth_counter_race_division 1 1 169 --flip 3 8
python3 -m research compass_growth_counter_race_division 1 1 13 --trace --full
```

`--flip` takes a zero-based probe number and a site. `--full`
materializes the entire certified patch. The default replay computes
only the required left columns, retaining every site in the exact
light cones of the requested observations. The Lean no-alarm claims
cover all time. The executable checks the finite interval it prints.
