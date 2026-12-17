# Which words can distinguish a halt?

The [original Rule 110 proof, §4.6](https://content.wolfram.com/sites/13/2023/02/15-1-1.pdf#page=37)
asks whether an F glider ever appears. In [Cook's compiler, §1](https://arxiv.org/pdf/0906.3248#page=1),
a spatial word occurs if and only if the simulated Turing machine
halts. A single cell displaying a time word is another exact signal.
No one location is prescribed in that statement.

## Why the collision means halt

Cook's Turing machine compiler makes the following two guarantees
work together.

1. Before halting, every cycle supplies some moving data. Groups of
   gliders called ossifiers meet these data and turn them into tape
   symbols. A bound on the gaps lets Cook choose a fixed spacing so
   the ossifiers never reach the stationary tape.
2. The halt instructions produce no fresh data. After the supply runs
   out, an ossifier hits the tape. The first group of four A gliders
   changes a neighboring symbol from C₂ to C₁. The second restores
   the target C₂. The third hits it again, and the altered neighbor
   now produces an F.

Cook identifies the spatial word `01101001101000` and the single-cell
time word `110101010111111` with this event. Either test works without
finding instruction boundaries. Their exclusivity concerns the legal
compiled starts. An arbitrary initial row could already contain the
spatial word. An arbitrary cyclic tag table also need not supply the
bound on gaps that Cook uses.

[Spacing and fixed backgrounds, §2.3](https://content.wolfram.com/sites/13/2023/02/15-1-1.pdf#page=10)
· [Compiler assumptions](https://arxiv.org/pdf/0906.3248#page=7)
· [F-producing collision, Fig. 12(z)](https://arxiv.org/pdf/0906.3248#page=19)

## What would work on Rule 30?

For Rule 30, such a marker would meet the observation requirement
of our [proof plan](../../project/proof_plan/README.md). We also accept an exact alarm at
a preassigned site. A fixed site and a free location are different
criteria. A false positive elsewhere can spoil the second test while
leaving the first intact.

**The current [Queue](../../compass_queue/overview/README.md) and [Ring](../../compass/ring/README.md)
encoders have no such freely translated marker.** Fix the cyclic tag
program. Every input produces exactly the same set of finite spatial
words, and exactly the same set of single-cell time words. The order,
time and place of occurrence can differ. The proof applies also to
[Shuttle](../../compass/shuttle/README.md) and [Beam](../../compass/beam/README.md), which
use Ring's initial rows. It does not apply to Rule 30 in general.

### What if we recognize a collision instead of a word?

Take a movie of **any finite duration** on one Queue input. Include
the incoming objects, their relative spacing, every cell of the
collision, and the departing objects. For the same program on
any other input, the entire movie recurs. One and the same shift
moves *every* pixel right by n cells and forward by n ticks.
The shift can exceed any bound. Even including every cell to the
right of the movie leaves this conclusion intact.

[Scene.replay and Scene.sameQueue](../../../Rule30/CookScene.lean) prove this
in Lean. They allow an arbitrary test of the movie, including a
family with no predetermined maximum duration. The observer may
check for required absences as well as presences. It must accept
on a finite clip, and the test must be independent of its absolute
position and start time. The same conclusion holds across inputs
on Ring and even across programs on the original Bell installation.

The proof chooses a common period for all rays from the leftmost
ray of the movie eastward. To cover h ticks beginning at site i,
start the wedge h sites farther left. Every later pixel lies in
that wedge. Adding enough periods gets past the target input's
start while preserving every relative coordinate.

There are two ways around this particular theorem.
Change the installation so that the inputs **do not** merely select
phases of one recurrent trajectory, or anchor the observation to a
physical place. [Panel](../../compass_queue/flare_panel/README.md) does both.
Its four-bit alarm cannot occur at the specified sites on any
unmarked input of its three-command program. Changing the location
or the program invalidates that guarantee. Excluding a word from
the undisturbed background alone would leave false positives during
writes or in debris from earlier commands.

An edge can specify where to look if the cells there carry a genuine
signal. The two [Bell exterior edges](../../compass/seal_control/README.md)
only encode the initial index and elapsed time. Even an expanding
solid block on a stripe has the same edge observations. The
[logical end of Queue](../../forward/local/README.md) changes by three addresses
per written bit. Two local probes can track writes with unbounded
external counts. The [Siren compiler](../../compass/siren/README.md) writes a
permanent pair of adjacent logical ones but a raw pair in the physical
row is ambiguous. On a different machine we have a genuine
[one-site test](../../quick_library/steer_signal/README.md) with no timing input.

## Recurrence behind a moving boundary

In coordinates moving right at speed one, the update at ray i is

```
x[i] ← x[i] XOR (x[i+1] OR x[i+2]).
```

Once the right exterior cycles, each extra ray to its left can at
most double that period. During a full cycle of the two neighbors a
bit either returns or toggles. Two cycles always suffice. For a
period-q right tail the transient takes fewer than 2^q ticks. The
blank tail cycles from time zero, as does the specific upper board
used by Ring.

A word at any time and place involves finitely many rays. Choose a
period p valid for all of them. If the word begins at time t and
site i after the transient, it begins again at time t+np and site
i+np for every natural n. The period depends on the occurrence.
This describes copies of a word. It does not assign a speed to a
glider.

Two starting phases of this moving trajectory see identical sets
of words. Starting later might miss an early signal, but a copy
appears again arbitrarily late. The finite encodings of both queues
place each input at just such a phase.

* [Cook.Marker.again and phases](../../../Rule30/CookReturn.lean) prove
  recurrence and invariance under changing the starting phase.
* [Cook.queue and Cook.ring](../../../Rule30/CookQueue.lean) apply that
  argument to the two families of Rule 30 seeds.
* [A moving readout with history](../../compass/ring_window/README.md) gives
  a separate obstruction for the marked pilot. Even saving every
  bit of a fixed-width strip moving right at unit speed does not
  distinguish all inputs.

## Checking an infinite row

[Cook.Marker](../../../Rule30/Cook.lean) specifies both word orientations.
[Cook.Marker.correct](../../../Rule30/CookSearch.lean) removes the infinite
search over space at any given start tick. For patch start a, length
L, period lengths p and q, word length n and start tick t, it
suffices to try every integer in the inclusive interval

```
[a − t − n − p, a + L + t + n + q].
```

Outside this region a whole period can be added or subtracted while
leaving every sample unchanged, including later samples of a temporal
word. [Cook.Simulation.correct and Cook.pass](../../../Rule30/Cook.lean)
give conditional reductions. They require an actual invariant,
progress, a final report and the exclusion of false alarms. They
do not establish the existence of a universal Rule 30 layout.

## Reproduce

```sh
lake build Rule30.CookSearch Rule30.CookQueue Rule30.CookScene
python3 -m unittest discover -s tests -p 'test_cook.py'
python3 -m research cook 1 01101001101000 256
python3 -m research cook 1 110101010111111 256 --temporal
```

Cook's particular Rule 110 words both occur even in the ordinary
single-one Rule 30 example, at starting ticks 73 and 199. The tests
check the cells with the independent runner. The command line's
time limit applies only to that replay.
