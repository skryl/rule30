# A generated Queue symbol reaches a recurring stationary receiver

Start the one-entry [Queue](../../compass_queue/overview/README.md) program that appends a
one when it consumes a one. Its initial tape has exactly one bit.
The same stationary receiver and 15-bit spacer are used for both
tapes. A fixed detector watches **01 at sites 0 and 1 on every tick**.

* On input 1 the first append writes a new one. Its physical data cell
  affects a stationary input more than 14,000 ticks later. The detector
  first reports at tick **25,310**.
* On input 0 the queue drains. The detector is silent forever.

The 66-cell patch has a period-155 left exterior and a blank right
exterior. The receiver tests a changing word once per 20 ticks. It
returns 861 times before the two stationary inputs separate. No
capture time is encoded as a command and no observation controls the
run. The spacer was found by searching finite trajectories.

**Scope.** This is exact recognition of a marked one for the copy
rule on the two one-bit tapes. On input 1 the initial one is already
marked, and the next tape starts with the generated marked one. The
proof checks both interpretations. It also checks that changing the
generated data cell alone can prevent the final report. An arbitrary
[Siren](../../compass/siren/README.md) program could first mark much later. No
construction here guarantees that its actual mark will control the
receiver or that all earlier signals will be rejected.

## Ordinary traces

The first 43 positive sites of the two installations agree. In
increasing site order, least significant bit first, sites 1 through
28 contain the word 0xABF1DE4, and 29 through 43 contain 0x7E4A.
The retained Queue rays start at site 44, the original tap 4. The
[recalibrated Queue](../siren/README.md) invariant continues at
every depth.

| Tick | Observation | Input 0 | Input 1 |
| --- | --- | --- | --- |
| 0 | Site 44 | 0 | 1 |
| 192 | Tape after the first command on input 0 | Empty | Still executing |
| 3,136 | Site 3,180 on the same moving ray | 1 | 0 |
| 17,220 | Receiver returns completed | 861 | 861 |
| 17,233 | Stationary site 29 | 0 | 1 |
| 17,234 | 1111 at sites 25 through 28 | No | Yes |
| 17,239 | 0110 at sites 25 through 28 | No | Yes |
| 22,630 | Permanent silence certificate | Yes | No |
| 25,310 | First stationary 01 | Never | Yes |

The strobe period is 64. On tape 1 the initial age is 7. The new
queue is at age 56 after 49 strobes. Its next address is 3. The
first difference from an otherwise identical queue holding a zero
instead is tap 4, moving ray −19. All higher rays agree. At tick
3,136 this tap occupies site 3,180. The raw cell is active low.
The copy program continues to issue commands indefinitely on the
same physical orbit, even after the detector reports.

At tick 17,233 both runs agree at **every site strictly left of 29**.
The bit on 29 is the complement of the sampled moving cell. It
decides the 1111 gate one tick later. A separate fixed word, 0110,
appears six ticks after this input on the one branch. The zero branch
also shows 0110 later, at tick 22,159 in the numerical replay. Its
01 detector remains silent. The four-bit word alone would give a
false positive.

## Single-cell diagnostics

Each comparison begins on an ordinary orbit. Change just the listed
cell once, then allow Rule 30 alone to evolve. No intervention occurs
in the two ordinary trajectories above.

| Original input | One diagnostic change | Verified consequence |
| --- | --- | --- |
| 1 | Site 3,180 at tick 3,136 from 0 to 1 | Site 29 is low at tick 17,233. The detector is silent forever. |
| 1 | Site 29 at tick 17,233 from 1 to 0 | The detector is silent forever. |
| 0 | Site 29 at tick 17,233 from 0 to 1 | First stationary 01 at tick 19,690. |

The first test concerns the newly generated symbol on the one
branch. The two tests at the pin cover both complete histories.
The negative comparisons and the ordinary zero run reach a closed
set of [safe prefixes](../../../Rule30/WatchRanks.lean). This proves
permanent silence independently of any replay horizon.

## The recurring receiver

The receiver also has a general theorem for arbitrary upper words.
Write y for the positive-site word starting at site 29. The four low
bits of y must represent one of 1, 2, 6, 9, 10 or 14. An activation
is the literal prefix 1001101 or 10011100 in increasing site order.
In arithmetic this means y modulo 128 equals 89 or y modulo 256
equals 57. Fixing all guard bits still leaves site 33 free to select
the outcome.

In every round both branches have the same cells through site 28 at
tick 13. The activation bit is at site 29. On activation the first
1111 at sites 25 through 28 occurs at tick 14, and the first literal
0110 occurs there at tick 19. Otherwise neither pattern occurs, and
the original 28 cells and valid four-bit constraint return at tick
20. The entire right word updates by twenty ordinary ticks with c
supplied by 0xF197F, low bit first.

```
y ← (2y + c) XOR (y OR floor(y/2))
```

This gives an exact stationary test for the first activation of that
growing word at any round. The proof verifies a finite set of
36-cell states with either possible incoming bit at **every** tick.
The actual upper word may be arbitrarily long. A Queue mounting
can occupy its high end with any finite spacer. Proving that the
activation language carries the general cyclic tag marked language
is open.

## Replays and proofs

```sh
make orbit_fast
python3 -m research watch_head_sentry --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_sentry.py
```

The replay samples every tick of the stationary detector, compares
the retained half-line to the Queue suffix at the writes and checks
the growing word until activation. The Lean proofs evaluate the
finite trajectories in the kernel. They use no values imported from
the replay.

Import [WatchHeadSentryReturn](../../../Rule30/WatchHeadSentryReturn.lean)
and open `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry`.

| Result | Lean modules |
| --- | --- |
| Finite invariant with arbitrary incoming bits | [Table](../../../Rule30/WatchHeadSentryTable.lean), [Lift](../../../Rule30/WatchHeadSentryLift.lean) |
| One whole round and exact continuous detectors | [Cycle](../../../Rule30/WatchHeadSentryCycle.lean), [Alarm](../../../Rule30/WatchHeadSentryAlarm.lean), [Drive](../../../Rule30/WatchHeadSentryDrive.lean) |
| Independent gate, pin and repeated returns | [Gate](../../../Rule30/WatchHeadSentryGate.lean), [Pin](../../../Rule30/WatchHeadSentryPin.lean) |
| General Queue mounting and selected write | [Install](../../../Rule30/WatchHeadSentryInstall.lean), [Source](../../../Rule30/WatchHeadSentrySource.lean), [Write](../../../Rule30/WatchHeadSentryWrite.lean) |
| Trajectory and silence certificates | [Proof](../../../Rule30/WatchHeadSentryProof.lean), [Readback](../../../Rule30/WatchHeadSentryReadback.lean), [Wait](../../../Rule30/WatchHeadSentryWait.lean), [Edit](../../../Rule30/WatchHeadSentryEdit.lean) |
| End-to-end transmission and exact verdict | [Transfer](../../../Rule30/WatchHeadSentryTransfer.lean), [Return](../../../Rule30/WatchHeadSentryReturn.lean) |
