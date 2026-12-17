# A generated child controls the next raw writer

On one Rule 30 trajectory let c[k] be the occupied-child bit of
round k. Pick a binary Boolean function r[k] for each round.
[Twig](../../../Rule30/HiddenTileTwigChain.lean) realizes

    c[k+2] = r[k+1](c[k+1], c[k])

at an exact spacing of **23,509 ticks**. Both arguments are physical
bits read after raw Queue moves. A chosen function acts on the
current outcome and a retained bit. The next writer reads its result.
The installer supplies the functions and an initial pair. No further
input or boundary updates occur during evolution.

One constant choice, XOR, gives the repeating sequence 110.
For the finite version with 3n+2 rounds the stationary oscillator
at site 0 breaks. **Each of the 2n+2 occupied children is individually
necessary.** Change any one at its precise tick and site, keeping
the entire rest of that row fixed, and the oscillator runs forever.
The same holds for the corresponding writer.

Import `Rule30.HiddenTileTwigCritical`. The namespace is
`Rule30.HiddenTile.Twig`. The [critical](../../../Rule30/HiddenTileTwigCritical.lean)
and [infinite](../../../Rule30/HiddenTileTwigParity.lean) theorems cover
finite and indefinitely renewed trajectories respectively. The
physical changes are separate causal comparisons.

## Location and semantics

In the finite installation let N be the index of the last round
and C be `center N`. In the infinite installation take C = 0.
Write T = 23509k and J = C − 15976k.

| Tick | Site | Observation |
| ---: | ---: | --- |
| T | J+4, J+7 | Incoming pair |
| T+15977 | J−15245 through J−15014 | 232-bit raw input |
| T+15977 | J−15216 | Writer tap |
| T+15983 | | Empty launch on zero |
| T+16075 | J−15123 | Child tap on one, zero on a miss |
| T+23509 | J−15972, J−15969 | Next pair, except on the terminal round |

The [same reader](../../../Rule30/HiddenTileSpruceClock.lean) uses header
0x3dac4126f, cut 32, period 2 and age 5. Each round starts a
singleton on the program (1, ε) with marked phase 1. A positive
writer appends 1 and reaches its marked child after 98 ticks.
A zero leaves an empty queue after six ticks. The zero at tick
T+16075 on this branch is an idle sample. The [transcript](../../../Rule30/HiddenTileCedarCycle.lean)
proves the exact raw duration and parses. `Twig.Raw` includes
the unique singleton value, the physical taps and equivalence
to an actual occupied raw launch.

For a pair (a,b), the current writer reads a. The next pair is
(r[k](c[k],b), c[k]). More generally each round can apply any
of the 256 maps on pairs to (c[k],b). For an occupied writer
or child veto the map instead receives (0,b). Thus one earlier
symbol can change the next generated bit while a separate one
remains available to the same operation. See [Turn.veto](../../../Rule30/HiddenTileTwigTurn.lean),
[Aligned.later](../../../Rule30/HiddenTileTwigEdit.lean) and
[Aligned.intervened](../../../Rule30/HiddenTileTwigChain.lean).

## Infinite supply

[Aligned.unbounded](../../../Rule30/HiddenTileTwigChain.lean) permits any
sequence of binary rules. Each position of the installed western
half-line is fixed by finitely many maps. [makeSame](../../../Rule30/HiddenTileTwigSame.lean)
and [stable](../../../Rule30/HiddenTileTwigStream.lean) give a shift of
39,485 cells per map. For ultimately periodic maps with preperiod
plus period K, [recurring](../../../Rule30/HiddenTileTwigPeriod.lean) gives
a finite patch between periodic exteriors. The western preperiod
plus period is bounded by 39485K + 2^(47018K). The same control
supply works for all four initial pairs.

With XOR and initial pair (1,0), [exampleRun](../../../Rule30/HiddenTileTwigPattern.lean)
makes infinitely many occupied and empty launches. In an edited
history, the sample k+1+m differs from the ordinary one exactly
when m mod 3 differs from 1. This is [Aligned.influence](../../../Rule30/HiddenTileTwigParity.lean).
The rule stays fixed and even the entire western continuation
is preserved at the return after the edit.

## The finite station

[uniformFeedback](../../../Rule30/HiddenTileTwigFeedback.lean) includes
the final round. Its occupied raw launch triggers both stationary
tests. `measuredAt` and `terminalVeto` in [Cancel](../../../Rule30/HiddenTileTwigCancel.lean)
link the actual final launch to the observations, including a
direct intervention on that last writer or child. The
[board](../../../Rule30/HiddenTileTwigBoard.lean) has fixed exteriors and
at most 158836 + 180539N patch sites. Changing the initial pair
only replaces the last eight patch cells.

The [Elm](../elm/README.md) output time is F = 23509N + 20300.
Set D = `Elm.date F`. On a positive launch the first 00100 on
sites 0–4 is at D − 40. The first difference at site 0 from
its value 101 ticks earlier is at D − 18. On a negative launch
all five sites follow the standard period-101 clock forever.
With N = 3n+1 and XOR, every earlier occupied launch k has
(N−k−1) mod 3 either 0 or 2. The XOR response therefore cancels
the terminal occupancy on any such veto. A terminal veto itself
suppresses the outgoing signal.

## Construction

* [Lift](../../../Rule30/HiddenTileTwigLift.lean) applies a fixed packet
  map and command 136937. The four possible short outputs have
  widths 9, 8, 7 and 11. Repeating 0100001000 for 14,000 ticks
  then using the 1,834-tick Spruce sequence gives 7,397 known
  high sites. The input pairs remain distinct.
* [Core](../../../Rule30/HiddenTileTwigCore.lean) places a common 13-bit
  word 0xac6 just below these sites. [Trace](../../../Rule30/HiddenTileTwigTrace.lean)
  checks all four ordinary and four edited histories. The low
  nine sites at release have value 190. The following 22
  suffice for commands 195167 and 496229.
* [Guard](../../../Rule30/HiddenTileTwigGuard.lean) proves that the
  continuation on the west is recovered in all eight cases.
  [Out](../../../Rule30/HiddenTileTwigOut.lean) obtains the four packet
  labels 4, 2, 3, 0 in pair order 00, 01, 10, 11. A veto on
  10 or 11 yields label 4 or 2 instead. A [Willow](../willow/README.md)
  map then produces the chosen next pair.
* [Last](../../../Rule30/HiddenTileTwigLast.lean) carries the selected
  final bit west at unit speed for 7,192 ticks. This puts the
  Elm writer and child on precisely the same lattice as all the
  earlier jobs. The choice to end at N belongs to the installation.

The repeated state has two live bits. Each turn renews the
singleton representation, including after a miss. There is no
unbounded queue of pending symbols here. The stationary result
uses a finite stopping index and a specified terminal launch.
The indefinitely renewed version has a moving observation site.
