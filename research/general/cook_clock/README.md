# Can a repeating clock screen out false alarms?

Fix the pilot table 10, 01, empty. It reports a one in phase 2.
Choose any positive period m. In both [Queue](../../compass_queue/overview/README.md) and
[Ring](../../compass/ring/README.md) there are **two tapes of the same length,
at most 3m bits**, with opposite verdicts. The silent tape reaches
the marked tape's complete initial row, shifted right by exactly the
elapsed time, after a positive multiple of m ticks.

This defeats any test of the whole moving row gated by that clock.
Even knowing the tape length makes no difference to this
counterexample when the clock period is fixed. The statement holds
for a clock specified before the input is known.

## What can the test see?

At tick t the reader sees site t+i for every integer i. It can
inspect the entire future from there. It may use t modulo m. It may
accept a [Cook word](../cook/README.md) only at particular sites and times
provided an allowed starting point (t, i) stays allowed at
(t+m, i+m). Examples include a fixed delay before checking begins,
a repeating grid of times and locations, and a cone expanding in both
directions at unit speed. Take a common multiple for several periods.

The detector must report on the marked input. Every such report
then has a copy in the silent run, with exactly the same clock
reading. A fixed absolute site, a slower ray and a reader with its
own growing list of past launches fall outside this argument.

## Equal-length witnesses

Use blocks 000 and 001. The first one, if present, fires in phase 2.
For the all-zero word the queue empties without firing. Replacing
one block increases the numerical tape code by an amount that depends
only on its position. The Ring digit before the changed bit also
changes, which is included in its increment.

| Layout | Increment at block zero | Factor per later block |
| --- | ---: | ---: |
| Queue | 128 | 512 |
| Ring | 416 | 4,096 |

Write G(n) for the sum of the first n increments. Among G(0)
through G(m), two agree modulo m. Call their indices r and s, with
r < s. Compare s blocks of zeros with r blocks of zeros followed by
s−r copies of 001. The code difference G(s)−G(r) is a positive multiple
of m. Multiplication by the fixed strobe period preserves this property.
[ClockPair](../../../Rule30/CookClockPair.lean) proves the arithmetic and both
source verdicts. [Clock](../../../Rule30/CookClock.lean) proves the physical
row identities and the alarm exclusions.

## All fixed tables

There is a second obstruction even when no pair of pilot inputs is
involved. Suppose a detector accepts some current moving row at
elapsed time t. On that *same* row it must still accept at t+m.
For each of the m possible residues of the initial phase, the set
of accepted phases is an initial segment, possibly empty or infinite.

Indeed, if phase a+m succeeds after t ticks, phase a can wait m more
ticks and see exactly that same row. Write a = mq+r, with 0 ≤ r < m.
In each class r either every q succeeds or one integer is the first
failure and all larger q fail too. A list of m optional thresholds
decides the result. [Cutoff](../../../Rule30/CookCutoff.lean) proves this and
gives a Boolean lookup procedure for the two encoders.

This is a separate existence claim for each fixed test. It gives no
algorithm for finding thresholds from the test description. Since
the input phase is computable, each such fixed test recognizes a
decidable language. In particular it cannot recognize the halting
set of a fixed universal program under an effective input map.

## Independent checks

~~~sh
lake build Rule30.CookClock
python3 -m unittest discover -s tests -p test_cook_clock.py
make orbit_fast
python3 -m research cook_clock queue --period 13
python3 -m research cook_clock queue --replay
python3 -m research cook_clock ring --replay
~~~

The search works modulo m in ordinary ticks and can find a shorter
example than the proof's bound. On 000 and 001 the displacement is
67,108,864 ticks in Queue and 13,312 in Ring. AVX-512 checks 273
cells in Queue, covering the header and 256 lower rays, with the
known zero tail on the right. In Ring it checks 3,349,508 cells,
covering the entire installed patch and the following right period.
Both comparisons start with independent encodings. The numerical
checks illustrate the general theorems. They are not premises of
the proofs.
