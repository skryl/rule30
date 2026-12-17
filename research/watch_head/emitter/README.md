# An active program bit at both ends of a growing queue

One literal inserted beside the [four-entry ROM](../rom/README.md)
changes **every ray at depth eight or greater, arbitrarily late**.
Its value travels on both the original right-moving ray and the
opposite, left-moving front. At each recognized instruction a
seven-cell test selects a moment when both ends write the same
table selector. One example alternates the two tables forever
while the number of live symbols tends to infinity. Changing
the active bit makes that same pair of tables drain any input.

The program bit affects actual Rule 30 evolution. The seven-cell
test is a read-only observation restarted at command entries.
Changing valid upper tiles leaves the lower drive unchanged. Recognizing
the entries still requires growing band comparisons and return
counts. There is no unrestricted pattern detector or universality
result here.

## Replay

```sh
make orbit_fast
python3 -m research watch_head_emitter
python3 -m research watch_head_emitter --mode 1
python3 -m research watch_head_emitter --word 11 --steps 1
python3 -m research watch_head_emitter --low ',1,,1' --high '11,,11,' --steps 1
python3 -m unittest discover -s tests -p test_watch_head_emitter.py
lake build Rule30.WatchHeadEmitterForever
```

The default low table is empty. Only the first high entry appends
a one. The input is a single one. With mode 0 the new one becomes
the next head.

| Mode | Command tick | Head | First coincidence | Selected table | Appendant | Next command tick |
|---:|---:|:---:|---:|---|---|---:|
| 0 | 0 | 1 | 15 | high | 1 | 469216 |
| 0 | 469216 | 1 | 469216 | low | empty | 476384 |
| 0 | 476384 | empty | 476384 | low | — | — |
| 1 | 0 | 1 | 15 | low | empty | 224 |
| 1 | 224 | empty | 224 | high | — | — |

The command at zero pops at tick 224 in both cases. Mode 0
then waits 458 returns at slot 1. For input `11` the first
pop takes 736 ticks, the terminal appears at 7904 and 14640
returns finish the extension at 14992096. These are independent
AVX-512 replays of finite prefixes.

## What the active bit does

A ray j at tick t denotes the ordinary site j+t. In this frame
Rule 30 updates each cell by

```text
x[j] ← x[j] XOR (x[j+1] OR x[j+2]).
```

Keep the ROM socket and tiles at nonnegative rays. In the seed
set ray −1 to the active bit c and ray −2 to 1. All sites farther
left are zero. Changing c changes just **one seed cell**. The
actual initial row for an input w is the whole moving row at
seed age `32 × launch(0,w) + 1`. By that age its two possible
patches can differ throughout the register. Both have zero left
background and the same 450-cell right period.

The socket keeps the OR on rays 0 and 1 high. Thus the conductor
at −1 carries c complemented on odd ticks. For the lower calculation
one can replace the whole socket by an alternating exterior at all
times. The source at −2 and its reference suffix return in four
ticks. The carry board uses a 32-tick strobe in both modes.

| Mode | Depths of the first seven carry taps below ray 0 |
|:---:|---|
| 0 | 11, 17, 18, 26, 27, 29, 31 |
| 1 | 11, 12, 14, 18, 19, 21, 23 |

The band for bit k runs strictly above its tap through ray −4.
It clears at precisely the multiples of 2^k strobes and has this
exact return period starting from every phase. Slots use k=5j.
The ROM pop, terminal, append and surviving-symbol proofs transfer
to these actual bands.

The left edge is at moving coordinate L=−2−2t at age t. From
age 6 onward its first seven cells are

```text
1 1 0 a 1 a a       a = c XOR (t mod 2).
```

The first three are fixed from age 1. Consequently the fourth
alternates forever. At offsets 4, 5 and 6 the update successively
forces 1, a and a. This gives a second copy of the conductor
without an intervention. Each odd ray j at or below −8 receives
the bit at age (1−j)/2. Each even such ray receives it at age
(4−j)/2. The period bound for a fixed lower ray j is
`4 × 2^(−j)`. Hence each of these differences occurs again
arbitrarily late on the same ray.

Even allowing different ages, opposite settings never agree on
the entire lower half-line. Unequal ages have different left edges
and at equal ages offset 3 distinguishes the settings. The
[separation proof](../../../Rule30/WatchHeadEmitterSeparate.lean) also uses
the upper seam and archive to exclude translated whole-row
coincidences between distinct inputs.

## A seven-cell first occurrence

Tile zero contains a four-bit classification mask. The rest
alternate between the two independent tables. For table number
u and original ROM tile i, read tile `1+2i+u`. Each table contains
its own four appendants, counts, marked-instruction signal and
input archive. The effective appendant in phase j on a one head
is entry j from table `c XOR mask[j]`. A zero head always pops
without appending. The mark and classification mask are independent.

Starting at any strobe, test five lower rays −10 through −6 as
a little-endian number and rays 712 and 713 as the two neighbors
of the classification target. The pulse is high when both neighbors
are zero. Accept the first of the following coincidences.

| Pulse | Five-ray value |
|---|---|
| Low | 0 |
| High | 3 or 18 |

The five-ray value is zero at entry. During ticks 1 through 14
it avoids all three numbers. At tick 15 it is 3 in mode 0 and
18 in mode 1. By then every program tile has returned. The first
hit is therefore at tick 0 for a low pulse and tick 15 for a high
one. At recognized command entries the pulse is high precisely for
a one head at an enabled mask position.

Let b be this pulse and measure local time from the coincidence.
The following are raw equalities on the same unmodified orbit.

| Observation | Value |
|---|---|
| Ray −10, and holding ray −8 between ticks 1 and 2 | (NOT c) AND b |
| Ray −6, and holding ray −3 between ticks 1 and 2 | c AND b |
| Ray −1 at tick 1 | c XOR b |
| Ray L+4 at tick 0, then the same ray at tick 1 | 1, then c XOR b |

Here L is measured at the coincidence. The last write moves
to arbitrarily deep rays in an infinite run. Its value equals
the selector beside the tables. The reader can use the near
copy alone. **Timing matters.** The lower signals are produced
at these relative times on every strobe. Changing the upper mask
alone changes which coincidence is recognized. It does not change
the lower trajectory.

## One orbit with unbounded growth

Use mask 5 and the following two tables.

| Phase | Low | High |
|---:|---|---|
| 0 | empty | 11 |
| 1 | 1 | empty |
| 2 | empty | 11 |
| 3 | 1 | empty |

Mode 1 empties any finite word. Mode 0 preserves the presence
of a one. For a fixed input convention, use its first bit as c,
taking zero on empty input. Start with a zero followed by n+1
ones. After the first pop the next phase is 1. At the k-th command
from there the queue consists of `n+1+floor(k/2)` ones. Even k
selects the low table and appends one symbol. Odd k selects the
high table and appends two. Both the near and remote writes
alternate, and the hold on ray −8 alternates with them. Replacing
the initial zero by a one gives a finite draining computation.
No programmed time bound occurs in this induction.

As a separate native check, starting with `1` and explicitly
setting mode 0 gives `11` at tick 15460576, after 15098 returns.
The same input in mode 1 is empty at tick 224.

## Verification and scope

[WatchHeadEmitterForever](../../../Rule30/WatchHeadEmitterForever.lean)
imports the complete formalization. Highlights in
`Rule30.HeadEmitter` include

* [Edge](../../../Rule30/WatchHeadEmitterEdge.lean) proves `echo`,
  `everyRay` and `active` for every program.
* [Release](../../../Rule30/WatchHeadEmitterRelease.lean) and
  [Write](../../../Rule30/WatchHeadEmitterWrite.lean) prove the first
  coincidence and the physical write identities.
* [Band](../../../Rule30/WatchHeadEmitterBand.lean) and
  [Scan](../../../Rule30/WatchHeadEmitterScan.lean) transfer all timing
  decisions, including the complete return of the band through
  the last surviving symbol's data bit.
* [Event](../../../Rule30/WatchHeadEmitterEvent.lean) proves `unique`
  and `transition`. [Trial](../../../Rule30/WatchHeadEmitterTrial.lean)
  proves the marked and empty-tape equivalences for the restarted
  moving observer. The input-to-mode function must be effective
  in any application. The examples use a constant or the first bit.
* [Growth](../../../Rule30/WatchHeadEmitterGrowth.lean) and
  [Forever](../../../Rule30/WatchHeadEmitterForever.lean) verify the
  example at every command, including its unbounded tape length.

The [replay](watch_head_emitter.py) checks the inner observations
and the seven left-edge cells with separate ordinary light cones.
The latter cannot depend on any bit farther right than the initial
seven cells. The [tests](../../../tests/python/watch_head/test_watch_head_emitter.py) also
check all masks, both settings, different table lengths and the
actual locations of the first taps.

One active bit gives two distinct lower trajectories. For a fixed
setting the lower stream is still common to all the tables and
inputs up to a time shift. The construction does not show how to
update the active literal from a previously computed result.
