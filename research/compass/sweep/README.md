# Unbounded searches with one retained write

A single command can visit arbitrarily many addresses on the same
Rule 30 orbit. At each address a raw cell decides whether to continue.
At the return, exactly the last address has changed in two interleaved
binary words. **Every address is written infinitely often.** Both the
write of a new high bit and a later command that reads that bit can
require arbitrarily many stages.

This uses the [Chime](../chime/README.md) finite patch, fixed blank
tails and moving scan. Rule 30 acts alone after compilation. The
observer looks up distances, measures time and recognizes a return
by allowing the outgoing travel time again after the final stage.
This is one fixed logical operation with a moving observer. A general
program interpreter and the required stationary halting signal
remain open.

## A choice made by an earlier write

```sh
make orbit_fast
python3 -m research compass_sweep 1 2 --steps 4
python3 -m research compass_sweep 5 6 --steps 4
python3 -m research compass_sweep --compare 14
python3 -m unittest tests.python.compass.test_compass_sweep
lake build Rule30.CompassSweepEncoding
```

| Start tick | First X,Y | Second X,Y | First addresses | Second addresses |
| ---: | --- | --- | --- | --- |
| 0 | 1,2 | 5,6 | 0,4 | 0,4 |
| 18,528 | 5,2 | 1,6 | 1 | 1 |
| 20,608 | 5,3 | 1,7 | 0 | 0 |
| 21,664 | 4,3 | 0,7 | 2,3 | 2,3,6 |

The first command writes record 4 of the pair. At tick 15,904
the output is visible at physical site 15,877. It is one in the
first run and zero in the second. Both runs next perform the same
two intervening commands. In the fourth command the first operand
at address 3 is one in both. The second operand is the earlier
output. The first run stops at 3 and changes Y, returning 4,1 at
tick 46,528. The second continues to 6 and changes X, returning
8,7 at tick 145,344.

For a separate comparison, change only site 15,877 just after tick
15,904 in the first run. All decisions in that command have already
been taken. The next two commands keep their dates. The later
decision at address 3 now continues, just as in the second run.
No return is possible through tick 54,752. We do not assign a
decoded register pair or a subsequent return to the edited future.

## Signals and command time

Records in order are X₀,Y₀,X₁,Y₁,… . Their interleaving is the
reflected binary Gray code of a rank n. The following description
uses n to explain the logic. The physical observer has no input n.

The first stage starts at the first zero bit j of n. Two cells per
tick suffice to find the address by the moving head. At j, use
L = 2^j and a unit of P ordinary ticks as in Chime.

* At L units the latch on tap j+1 displays the complement of record
  j. The receiver has a physical XOR write by 6L units.
* Tap j+2 displays record j+1 at L or 7L units. Six blocks of L
  units later the same tap displays the XOR of the two records.
  Which pair of dates to use is fixed by the value of tap j+2 at
  2L units of the reference stream for the board.
* Zero ends the search with a final stage of 1+32L units. On one,
  record the delay D = (33+16j)L, take the next moving scan D units
  from this stage's beginning, and allow D units again after that
  nested search returns. The tentative write controls whether the
  next scan stops at j+1.

The event at trial tick t checks only measurements available by t.
A continuing stage gives its child a budget of t−2PD ticks. This
bounds recursion for every trial without bounding the possible
number of stages of one successful command. The predicate restarts
at the resulting row. A separate complete-row decoder recovers
both words and the payload at all such returns.

## Why restoration works

Promotion changes the stage rank from n to n+L. It sets the first
zero and leaves higher binary bits alone. The two records being
compared have XOR equal to binary bit j+2 at this stage. Thus the
last address k is the least index with binary bits k and k+2 both
zero. The trace is every zero position through k, in order.

The final rank complements exactly bits 0 through k of the initial
rank. Only Gray record k changes. In the base case k=j, the rank
just goes up by one. Otherwise the child starts at n+L and ends
at a multiple of 2L. Adding L there restores exactly bit j. The
[phase sum](../../../Rule30/CompassSweepTime.lean) advances by D on both
legs. This gives the stated time formula by induction, and the
physical write at k gives precisely the retained logical value.

## Returns and unbounded depth

No two consecutive commands above the lowest level can both grow
the binary width. On a fresh write at k+1, bits k and k+2 become
zero, so the next target is at most k. On the other hand, if all
commands avoided zero, the lower bound on every remaining target
would increase by one per step. The [four-command argument](../../../Rule30/CompassSweepCascade.lean)
would force width growth faster than the bound. Thus zero recurs.
Writing j makes records j and j+1 unequal. Writing j again requires
an intervening write of j+1. Every address therefore recurs.

The number of adjacent unequal pairs never decreases and increases
on a write of zero. Each such pair needs a zero at one of two
binary positions two places apart. At a fresh write the count is
at most twice the number of promotions plus two. Thus every orbit
has commands with arbitrarily many physical decisions.

A fresh write at k+1 sets that record to one. Until the next target
k all intervening targets are below k, preserving both operands
of the later test. This later scan also has unbounded depth. A
single changed output at 29L units of the last stage changes its
later decision. A second ordinary input obtained by toggling binary
rank bit k+2 makes the same changed decision. Through the original
write and all intervening commands both ordinary runs have identical
address lists and dates. At the later choice one targets k and the
other k+3, in opposite words.

## Proof and replay

Lean results are under `Rule30.Rotor.Front.Pair.Compass.Sweep`.

| Files | Results |
| --- | --- |
| [Target](../../../Rule30/CompassSweepTarget.lean), [Action](../../../Rule30/CompassSweepAction.lean), [Restore](../../../Rule30/CompassSweepRestore.lean), [Time](../../../Rule30/CompassSweepTime.lean) | `choose`, `change`, `restore`, `Panel.inside` |
| [Gate](../../../Rule30/CompassSweepGate.lean), [Stage](../../../Rule30/CompassSweepStage.lean), [Path](../../../Rule30/CompassSweepPath.lean), [Event](../../../Rule30/CompassSweepEvent.lean), [Visit](../../../Rule30/CompassSweepVisit.lean) | `Panel.decision`, `feeds`, `exactTrace`, `tested`, `written` |
| [Orbit](../../../Rule30/CompassSweepOrbit.lean), [Cascade](../../../Rule30/CompassSweepCascade.lean), [Recurrence](../../../Rule30/CompassSweepRecurrence.lean), [Mass](../../../Rule30/CompassSweepMass.lean), [Depth](../../../Rule30/CompassSweepDepth.lean) | `width`, `floor`, `repeated`, `nondecreasing`, `unbounded` |
| [Valley](../../../Rule30/CompassSweepValley.lean), [Return](../../../Rule30/CompassSweepReturn.lean), [Protect](../../../Rule30/CompassSweepProtect.lean), [Edit](../../../Rule30/CompassSweepEdit.lean), [Feedback](../../../Rule30/CompassSweepFeedback.lean), [Raw](../../../Rule30/CompassSweepRaw.lean) | `uses`, `Panel.exactReturns`, `forced`, `marked`, `delayed`, `directed` |
| [Twin](../../../Rule30/CompassSweepTwin.lean), [Fork](../../../Rule30/CompassSweepFork.lean), [Comparison](../../../Rule30/CompassSweepComparison.lean), [Witness](../../../Rule30/CompassSweepWitness.lean), [Encoding](../../../Rule30/CompassSweepEncoding.lean) | `paired`, `opposite`, `Panel.chooseOther`, `recurrent`, `feedback`, `loop`, `fixed` |

The [replay](compass_sweep.py) uses the physical signals first,
then checks arithmetic and replays the observed sites on a direct
orbit. An AVX-512 run from 0,0 with saved payload `0` checked 103
stages in 48 commands through tick 6,988,544. The [tests](../../../tests/python/compass/test_compass_sweep.py)
also compare entire patches for small inputs.
