# A stationary path verifier for every finite two-counter table

`Rule30.DoubleLiveRoutePaths` and `Rule30.DoubleLiveRoutePathsCausal` give
a Rule 30 row for any ordinary INC, DECJZ, HALT program with `M = m+1`
labels, any start label, natural inputs X,Y and finite horizon H. One
fixed 137-cell detector at sites −64 through 72 suffices. At **every**
tick t, `Paths.pulse` proves

    fires(t) ↔ t = deadline(m,H) and the program halts by H.

Thus the detector is silent forever for a negative answer. No observer
chooses the right history or filters the reads. The width, position and
single possible alarm date are the same across all tables, starts and
inputs of the chosen M,H.

## Construction

Enumerate all `(7M)^H` paths. A step specifies a destination and one of
INC X, INC Y, either branch of DEC X, either branch of DEC Y, or a wait
at HALT. Start displacements at (0,0). Update them according to the
hypothetical moves, ignoring the table and the inputs. Each step checks
two literals.

* The proposed edge is present at the current label.
* The branch agrees with `0 < X + dx` or `0 < Y + dy`. For INC and
  wait this literal is constant true.

One final literal checks HALT at the destination. Every clause therefore
has exactly `2H+1` literals. HALT loops on itself. The only path passing
all edge checks is the actual run, and this path passes its last check
exactly when the program halts by H. The proof uses the true history
for uniqueness and intervention placement. The compiler never calls it.

The four-state Cross packet stores levels 2 for a live conjunction, 0
for its failure and 3 for a past success. At each literal only one command
depends on its value. True uses `0000` and false uses `0100`. The join
word `23` starts the next conjunction while retaining any success. The
final word `0120` produces level 0 on acceptance and 2 on rejection.
The Cross clock charges two units for command 3 and one for the others.
Each unit consumes 546 Rule 30 ticks. The physical patch is obtained by
the usual inverse control-tape construction, so locality of a query in
the command word does not imply locality in the initial patch.

    duration = (8H + 7)(7M)^H + 4
    extent   = 42 duration + 15 + 85720 duration
    start    = −66 extent
    width    = 72 extent + 102
    deadline = 13 extent + 4

The left tail alternates and the right tail is blank. `compact_pulse`
allows a separately checked shorter delay. Python `install` uses this
option and `uniform_geometry` gives the uniform dimensions above.

## Physical intervention

Take any boundary after j checks in the true history at zero-based
path index i. Write `n = (8H+7)i + 4j`. On tick `546n+1` the site
`6 extent − 252n + 72` holds the negation of the conjunction so far.
`Paths.critical` proves that flipping this one cell now causes detection
exactly at the original deadline iff the checked prefix failed and the
remaining suffix passes. In particular, on a successful history every
such flip prevents detection forever. At the boundary after the last
literal it **always reverses** the answer, by `Paths.reverse`.

The Python tests check the unique history and all its intervention
boundaries. They replay both alarm outcomes and both final flips directly
from compact Rule 30 boards. An additional example with an actual
DECJZ, a noninitial clause and an initially zero X can be run with

```python
from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_paths.double_live_paths import install, boundary, probe

row = install((Instruction("decX"),), State(0, 0, 0), 1)
point = boundary(row, 1, 3, 3)
assert probe(row, point) == (1, False)
assert probe(row, point, flip=True) == (1, True)
```

## Limit

The family is exponential in H. `Paths.family` expresses unbounded
halting by existence of a successful member with some H. This still
requires a new installation for each horizon. [Balanced reachability](../../two_reach/overview/README.md)
reduces the cost of the same bounded question.
