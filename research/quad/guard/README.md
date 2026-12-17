# A nonregular alarm on one fixed moving line

Read **one ordinary Rule 30 cell** at sample $s=0,1,2,\ldots$.

$$
t=2148+14222s,\qquad x=-634-4310s.
$$

Report at the first one. These constants and the test are the same
for all inputs. From one sample to the next a reader could move left
for 4,310 ticks and hold for 9,912 ticks. It needs no count of visits,
record comparison, knowledge of the input or measurement of a gap.
This is a prescribed observation path. The signal that reaches it and
the write it reads occur on the unedited orbit.

The input is a finite instruction string for a counter starting at zero.

| Symbol | Operation | Alarm condition |
| --- | --- | --- |
| I | Increment | Never |
| D | Decrement | Would go below zero |
| Z | Test without changing the count | Count is zero |
| . | Hold | Never |

The alarm is exact, including its first sample. For $n$ increments
and then $m$ decrements the line fires if and only if $m>n$, at
sample $2n$. If $m\leq n$ the entire sampled line stays zero forever.
The required language is nonregular **even on the raw bits of the
initial patch**.

## A local input code

An instruction occupies two of the [Choice](../choice/README.md) stations.
There are 18,532 cells per instruction and 23 phases of the code.
Every bit of a block is fixed by its symbol, its index modulo 23 and
its offset within the block. No execution result enters the encoder.
There is a fixed 42-cell marker at the right, then a blank half-line.
The left continuation repeats idle instructions with period 426,236
and a fixed absolute phase.

In particular, a block of 23 increments and a block of 23 decrements
each have a fixed bit string. Appending either block leaves all earlier
blocks unchanged. A finite automaton reading the initial patch from the
marker toward the left would need distinct states after every number
of increment blocks. If two counts $i<j$ gave the same state, appending
$j$ decrement blocks would have to give the same answer on both.
Only the shorter prefix alarms. The [proof](../../../Rule30/Quad/GliderGuardWord.lean)
works on the actual cell strings.

## What sets the timing

A slow transfer takes 7,134 ticks and a fast one takes 7,088. The first
station sets a control bit and the second uses the result of the first
transfer. It either copies or complements that bit.

| Symbol | First bit | Second operation | Ticks for the pair |
| --- | ---: | --- | ---: |
| I | 0 | Copy | 14,268 |
| D | 1 | Copy | 14,176 |
| Z | 1 | Complement | 14,222 |
| . | 0 | Complement | 14,222 |

If $c$ is the count before instruction $s$, its marker arrives at
$14222s+46c$. The count is carried by the difference between physical
arrival and the observation schedule. The detector never computes it.

The first station tests two waiting cells every 46 ticks. At positive
count the observation comes before the active write and the lower
member is still zero. At zero count the observation sees the active
write. A D or Z selects the lower member and changes it to one.
The next tick at the same site gives one as well. The written ray
is back to zero seven ticks after the write.

The proof needs a nonnegative count only up to the first alarm. A
silent sample preserves this invariant. That gives both the exact
first hit and silence throughout an infinite idle continuation.
Subsequent samples after a hit are immaterial.

## A single write can change the verdict

Start with II or ID and follow with *any* common instruction string.
At tick 16,416 the second instruction has changed one member of its
pair. In a separate experiment restore just that member. The immediate
response disappears. The next station changes which transfer it uses.
For every continuation, the edited alarm then agrees with the ordinary
alarm for the other prefix.

| Original prefix | Site restored | Balance after two, ordinary | Balance after two, edited |
| --- | ---: | ---: | ---: |
| II | −4,910 | 2 | 0 |
| ID | −4,898 | 0 | 2 |

As an example append $n$ increments and $n+1$ decrements. The ordinary
ID run first alarms at sample $2n+2$ and the edited run stays silent
forever. For II the two outcomes exchange. The distance and delay
between this single physical write and its effect on the line have
no fixed bound.

## Replay and scope

```sh
make orbit_fast
python3 -m research quad_guard IDIIDDD
python3 -m research quad_guard IDIIDDD --flip
python3 -m research quad_guard IIIIDDDDZ
python3 -m unittest discover -s tests -p test_quad_guard.py
lake build Rule30.Quad.GliderGuardReach
```

The [replay](quad_guard.py) reads the line and separately checks the
gate history. The native run for 23 increments followed by 46 decrements
gave its first high at tick 656,360, site −198,894. A finite replay
cannot certify infinite silence.

This is one pass over a finite program. An alarm, if present, occurs
within the input's instruction slots. There is no common time limit
across all inputs. A universally executing machine would need a way to
use the zero result to direct further computation on growing memory.
The line test also differs from detecting an unqualified pattern
anywhere in the diagram or watching a stationary column.

## Lean results

The namespace is `Rule30.Quad.Glider.Guard`.

* [Seed](../../../Rule30/Quad/GliderGuardSeed.lean) and
  [Read](../../../Rule30/Quad/GliderGuardRead.lean) prove the local code,
  counter recurrence, direct read, first-hit equivalence and detector.
* [Limit](../../../Rule30/Quad/GliderGuardLimit.lean) and
  [Word](../../../Rule30/Quad/GliderGuardWord.lean) prove the comparison,
  unbounded first detection time and physical nonregularity.
* [Link](../../../Rule30/Quad/GliderGuardLink.lean) and
  [Phase](../../../Rule30/Quad/GliderGuardPhase.lean) establish the local
  write, use by the second station and the shifted timing invariant.
* [Switch](../../../Rule30/Quad/GliderGuardSwitch.lean) and
  [Reach](../../../Rule30/Quad/GliderGuardReach.lean) prove the single-cell
  diagnostic and both directions of the arbitrarily delayed change.
