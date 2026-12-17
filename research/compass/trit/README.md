# A ternary counter loop and a limit on its programming

On the same Rule 30 orbit, [Sweep](../sweep/README.md) can test all
digits of a changing register Y. When Y is positive, it decreases by
one and X is preserved. When Y is zero, X increases by one and Y
reloads. **Every valid orbit has arbitrarily many consecutive complete
passes of this loop** at every chosen low width, arbitrarily late and
with arbitrarily large starting X. The orbit has a third operation as
well. It transfers a ternary digit of X into Y, which can change the
very next choice.

There is also an exact obstruction. **Every pair of initial Sweep
ranks eventually has a common future**, even outside the ternary
encoding. For each fixed computable predicate of the rank, eventual
acceptance is decidable. The same conclusion holds for one fixed
computable observation of the moving row at every tick on one fixed
board. This restricts this particular simulation. It leaves open
absolute fixed-site detectors, other input-dependent physical data,
and other Rule 30 constructions.

## One observed bit determines the next operation

```sh
make orbit_fast
python3 -m research compass_trit --compare 0 0
python3 -m research compass_trit --compare 1 0
python3 -m research compass_trit --initial 1 2 --steps 4
python3 -m research compass_trit --rank 115 --steps 8
python3 -m unittest tests.python.compass.test_compass_trit
lake build Rule30.CompassTritEncoding
```

The following two ordinary runs use the same empty payload. Only
the finite initial patch changes. Coordinates in this table are
physical sites relative to the start of each run.

| Observation | Rank 24 | Rank 56 |
| --- | --- | --- |
| Initial X,Y | 0,2 | 2,2 |
| At tick 1,056 after division | 0,2 | 0,0 |
| Site 12,485 at tick 12,512 | 1 | 0 |
| Second command addresses | 1,2,5 | 1,2,6 |
| Second return | 56,768 | 89,536 |
| New X,Y | 0,1 | 1,2 |

This same site and tick distinguish the two operations for every
arbitrary quotient x with initial X equal to 3x or 3x+2 in the
specified pair of encodings. Both start with Y = 2. The division
transfers the low trit of X to Y. Both runs then have X = x. The
first decreases Y, the second increases X and reloads Y.

A separate intervention changes only site 1,029 at tick 1,056 of
the first run. Both early promotions still occur. The deciding bit
changes to zero, the scan passes address 5, and no return is possible
through tick 56,768. This comparison has no claim of a decoded
future after that edit. Ordinary runs have no interventions.

At any low width d+1 the pair differs in just binary rank bit d+5.
The two initial promotions still end at tick 12,512 on the empty
board. The deciding ray is tap d+5. The two output pairs are
(x,2·3^d−1) and (x+1,3^(d+1)−1).

## Register operations

Use the [same effective compiler](../chime/README.md) with blank
tails and an optional saved payload. The two numbers here are
projections of the rank at a command return. They have a different
meaning from Sweep's interleaved binary words.

A valid binary rank has no substring 101. Read consecutive overlapping
triples from low to high. A triple with different outside bits emits
nothing. The other triples 000, 010 and 111 emit respectively 0, 1
and 2 as successive low-to-high digits of a ternary integer C. High
zeros emit zeros indefinitely. Every C can be encoded effectively.

The Sweep target is the first 000 or 010. At a positive target the
digit increases by one and moves left one position. All earlier
twos become zero, so C increases by one. At target zero the digit
instead drops out, giving floor(C/3). Both operations preserve the
validity condition.

For low width w let M = 3^w. Set X = floor(C/M) and Y = M−1−(C mod M).
These can be set independently for arbitrary X and 0 ≤ Y < M.

| Physical condition | X after the command | Y after the command |
| --- | --- | --- |
| Positive target, positive Y | X | Y−1 |
| Positive target, zero Y | X+1 | M−1 |
| Target zero, w > 0 | floor(X/3) | (2−X mod 3)·3^(w−1) + floor(Y/3) |

In the last row, the factor in parentheses means two minus the
remainder of X modulo three. For w = 0, Y stays zero.

On the empty board, the edge condition is exactly one at site −6
after 3 ticks and zero at site 400 after 416 ticks from the current
entry in its local coordinates. The zero test uses the physically
observed list of scan addresses. Count starts of runs of three
consecutive absent addresses before the terminal address, including
overlaps. Each is a skipped 111. Y is zero exactly when the count
reaches w. Neither signal decodes C or reads the rank.

A prefix of M mismatches gives a chosen input room for the first
countdown and reload. In the third replay example the values run
(1,2), (1,1), (1,0), (2,2), (2,1). Later complete passes require
no further preparation. The width is a fixed decoder parameter for
each interpretation, so Y has the indicated finite capacity. There
is no fixed upper bound on admissible widths or on X.

## Why long runs of complete passes recur

A mismatch at address i means binary bits i and i+2 differ. On a
valid input, a positive target moves one mismatch from i−1 to i.
A target of zero adds a mismatch at zero. Thus the sum of i+1 over
all mismatches increases by one on every command. If the mismatch
count is m, the sum is at least m(m+1)/2. The count increases only
on divisions.

If some fixed length of consecutive increments never occurred from
a given time onward, every block of that length would have a division.
The count would grow linearly in the number of blocks, contradicting
the quadratic bound. Inside a long enough division-free interval,
advance to a multiple of M. Now each M commands decrement Y from
M−1 through zero, increment X and restore Y to M−1. This argument
works from every valid starting rank and after every prior return.

## Why the single transition cannot carry a general program in the rank

Deleting the lowest binary bit projects a Sweep command to one
command of the same kind or a hold. A hold occurs at target zero,
and consecutive holds are impossible. Once two projections agree,
the two ranks agree above the low bit. Within two more steps their
bit 2 is zero. If the low bits differ, one extra command on the
side with low bit zero makes the ranks identical.

Induction on binary width now shows that ranks below 2^b meet
within 3·(2^b−1) commands on each side. Every subsequent sequence
of rank values and return intervals then agrees, up to the offsets
at the meeting. For valid ranks, the mismatch sum above gives the
exact command offset relative to rank zero.

If a fixed rank predicate holds cofinally along rank zero, every
input eventually reaches it. Otherwise there is one rank m on
that orbit after its last hit. Search any input only up to the
meeting bound with m. This gives a finite decision scheme for
each predicate, **nonuniform in the predicate**. The proof supplies
no general way to compute the choice of case or the cutoff from
predicate code.

For a fixed board, a fixed moving-row observation can be checked
at every tick of one command and folded into a predicate of its
starting rank. This includes observations between returns. In
contrast, an absolute laboratory site has a moving coordinate
that depends on the elapsed time. The argument does not apply
to such a detector.

## Verification

Lean results are under `Rule30.Rotor.Front.Pair.Compass.Trit`.

| Files | Selected results |
| --- | --- |
| [Digits](../../../Rule30/CompassTritDigits.lean), [Tail](../../../Rule30/CompassTritTail.lean), [Action](../../../Rule30/CompassTritAction.lean), [Pad](../../../Rule30/CompassTritPad.lean), [Pack](../../../Rule30/CompassTritPack.lean) | `cut`, `increment`, `transition`, `unpack` |
| [Counters](../../../Rule30/CompassTritCounters.lean), [Divide](../../../Rule30/CompassTritDivide.lean), [Carry](../../../Rule30/CompassTritCarry.lean), [Signal](../../../Rule30/CompassTritSignal.lean), [Edge](../../../Rule30/CompassTritEdge.lean) | `counterStep`, `zeroTest`, `signal`, `Panel.observed` |
| [Moment](../../../Rule30/CompassTritMoment.lean), [Growth](../../../Rule30/CompassTritGrowth.lean), [Intervals](../../../Rule30/CompassTritIntervals.lean), [Loop](../../../Rule30/CompassTritLoop.lean), [Room](../../../Rule30/CompassTritRoom.lean), [Transfer](../../../Rule30/CompassTritTransfer.lean) | `quadratic`, `growth`, `recurring`, `repeated`, `restart`, `branch` |
| [Project](../../../Rule30/CompassTritProject.lean), [Merge](../../../Rule30/CompassTritMerge.lean), [Predicate](../../../Rule30/CompassTritPredicate.lean), [Moving](../../../Rule30/CompassTritMoving.lean) | `project`, `coalesce`, `offset`, `fixedPredicate`, `Panel.moving` |
| [Slab](../../../Rule30/CompassTritSlab.lean), [Pair](../../../Rule30/CompassTritPair.lean), [Route](../../../Rule30/CompassTritRoute.lean), [Selector](../../../Rule30/CompassTritSelector.lean), [Pass](../../../Rule30/CompassTritPass.lean), [Edit](../../../Rule30/CompassTritEdit.lean) | `starts`, `outcomes`, `fork`, `Panel.select`, `bypass`, `denied` |
| [Lines](../../../Rule30/CompassTritLines.lean), [Fixed](../../../Rule30/CompassTritFixed.lean), [Program](../../../Rule30/CompassTritProgram.lean), [Encoding](../../../Rule30/CompassTritEncoding.lean) | `edgeSignal`, `decideNext`, `Panel.operation`, `cycles`, `loop`, `install` |

The [replay](compass_trit.py) reads each command from the orbit
before checking the arithmetic. With width two, payload `0` and
initial rank zero, an AVX-512 replay checked 48 commands through tick
6,988,544, including eight divisions and three reloads. The
[tests](../../../tests/python/compass/test_compass_trit.py) also cover compilation, the
branches, the edit and finite coalescence examples.
