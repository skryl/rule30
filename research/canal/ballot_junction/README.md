# An autonomous source for two repair ports

Three free cells on the eastern edge of a phase-11 Canal half-line
compute a Boolean result in the ordinary Rule 30 orbit. The result
drives two later cells, with a one-bit causal test between them.
A fixed four-cell modification of the surrounding medium connects
this operation to all four inputs `pq1` of the cyclic tag program
`(0,1,01)` and the [reusable repair ports](../ballot_repair/README.md).

## The three-input operation

Assume the ordinary medium through B at phase 11. Put bits a, b, c
at B+1, B+2, B+3 in that order. Leave everything farther east free.
Define `f = a OR NOT (b OR c)`.

| Tick | Site | Physical value |
| --- | --- | --- |
| 14 | B−7 | !f |
| 33 | B−15 | !f |
| 53 | B−22 | f |

The values at 14 and 33 hold even with a fresh arbitrary eastern
boundary bit on every update. At 33 the **whole interval** from B−40
through B−15 is fixed except for its highest bit, which equals !f.
Flip just that highest bit, run 20 ordinary steps, and the new value
at B−22 is !f. The 19-bit interval through B−22 again differs only
in its highest bit, independently of the eastern suffix.

## A complete sender

Take B = 533m with any positive m. Use the natural phase-11 background
through B+410, except for the following changes.

* Put !p and q at B+1 and B+2. Both input cells are independent.
* Flip the ordinary cells at B+3, B+4, B+9 and B+14 on every input.

All sites from B+411 east are arbitrary. Now c is zero and f is
`NOT (p AND q)`. No cells are written during the ordinary trajectory.

| Tape | Commands 8, 9, 10, 11 | Later behavior |
| --- | --- | --- |
| 001, 011, 101 | 1, 01, 1, 1 | 01, 1, 1 forever |
| 111 | 01, 1, 0, ε | first empty at tick 129 |

The first eight tapes use literal slots at B−1 through B+6 on
ticks 0 through 7. At tick 14, include B−8 if B−7 is high, then
include B−10. For round n from zero, put

```
s = B − 41 − 82n
T = 33 + 258n
```

Use the three [repair readings](../ballot_repair/README.md) at s, starting
at T, for commands `9+3n, 10+3n, 11+3n`. The infinite case follows
from pulse propagation. Each canonical pulse entering the next
station forces all three readings.

**The stationary column acknowledges continuation.** The first
vertical `1001` at −3 ends on tick `1677m+8` on each infinite input.
The 111 trajectory stays silent forever. For an empty-tape reading,
observe the designated tape on the moving schedule. Using absence
of the stationary acknowledgment requires a deadline.

## Causal substitutions and reuse

Each of the three generated sites in the first table admits an
independent single-flip diagnostic on the very same initial row.
Each single flip exchanges the halt and continuation outcomes. The
two later sites also admit a paired change in the same run. It
restores the decision after interchanging tapes `1` and `01` at
command 9. The first and later changes together are outside this
interface.

On every continuing branch, including a rescued 111 input, the entire
88-bit repair inlet occurs at B−205 on tick 549. From there, any
number of rounds of either matched flips or ordinary operation can
precede the final test. If there are n such rounds, a single unmatched
change empties the tape at command `17+3n`. A matched final pair keeps
the computation running forever. With `5+2n ≤ 13m` the stationary
column is still downstream. It sees the same acknowledgment date
on success and remains quiet on failure.

The four substrate changes and two data bits generate the launch.
The interventions are external diagnostics. Arbitrarily many new
control inputs from an unbounded growing tape remain an open problem.

## Checks

```sh
lake build Rule30.CanalBallotJunctionSeriesClock
python -m research canal_ballot_junction 11
python -m research canal_ballot_junction 11 --switches 100 --prefix 11 --final 01
python -m research canal_ballot_junction 00 --switches 011 --east 110
python -m unittest discover -s tests -p test_canal_ballot_junction.py
```

In namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction`,

* `logic`, `Sense.logic`, `Nine.copy` and `Nine.drive` give the free
  three-bit interface and direct physical causality.
* `Seed.controls`, `Seed.display` and `simulation` prove the tape
  readings. `Seed.cause`, `receiver` and `acknowledgment` cover the
  first stationary reports and their quiet controls.
* `Seed.repair`, `Seed.readyAgain`, `Seed.stop`, `Seed.ongoing`,
  `intervention` and `serial` certify repeated use and the final
  acknowledgment for every finite matched prefix.

The replay compares sampled cells with independent logical deletion
and append operations. All sample windows come from one finite light
cone per run. The all-time claims use the Lean proofs.
