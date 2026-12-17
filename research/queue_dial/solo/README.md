# A four-cell reset selects the live Queue path

One 75-cell patch, one moving detector and a fixed strobe period
support the eight [Dial Tri](../tri/README.md) inputs. The physical
test runs **every ordinary tick from initialization**. It recognizes
only the intended input's clock pulse. Three independent, generated
Queue symbols decide the output. The alarm ever fires exactly when
the corresponding cyclic tag computation eventually empties.

[Dial Tall](../tall/README.md) let all eight paths through, including
highs between the commands of a nonhalting input. Resetting the same
four cells on every installation resolves that ambiguity for this
program. The new encoder needs only the initial age. It does not
compute the later tape, its launch time or its outcome.

## Installation

The cyclic table is `(0, 1, 1111, 0, 1, 01, 1, 0, 0)`. For input bits
a, b, c take the initial tape `!c c 1 b !b 1 !a a`. Encode a word w by
its Binary age at command zero, equal to five plus twice the sum of
(1 + bit) × 2^i over positions i from zero.

1. Take the 71-bit word `0x6be71ec8a77517641e`.
2. Apply `z ^= (z >> 1) | (z >> 2)` exactly 112 × (initial age − 733)
   times. This is at most 16,352 ticks of the moving map.
3. Place `(z << 4) | 8` at sites 1 through 75, low bit first. The
   west is the fixed phase-zero Canal, and the east is all zeros.

All boards have the four-cell word 0001 in spatial order. The
71 cells to the east are different phases of one fixed reference.
After installation there are no edits, external triggers or timing
instructions. The loaded table begins at site 65 in the moving frame.

## One local decision

At tick t inspect sites t + 1 through t + 75. Test a fixed set
of 16 masked patterns, all ignoring sites t + 18, t + 24 and
t + 35. These three sites are the genuine moving Queue taps of
ranks 17, 14 and 9. On the first clock pulse they contain !a, !b
and c from the ninth, sixth and first positions of the entirely
generated tape `c 1111 !b 01 !a`. Two or more affirmative votes
produce a high. Replacing any of the three inputs on a diagnostic
copy changes the vote as expected and leaves the clock pulse intact.

| abc | First pulse | Output | Source |
| --- | ---: | --- | --- |
| 000 | 54,937,680 | Low | Cycles |
| 001 | 54,994,800 | Low | Cycles |
| 010 | 53,104,464 | Low | Cycles |
| 011 | 53,161,584 | High | Empties |
| 100 | 40,243,280 | Low | Cycles |
| 101 | 40,300,400 | High | Empties |
| 110 | 38,410,064 | High | Empties |
| 111 | 38,467,184 | High | Empties |

Exactly these first pulses recur every 67,108,864 ticks, one row of
the table per input. The detector has no phase input. It never
accepts one of the other seven paths. The full moving word repeats
after twice that period. Two patterns per input account for the
two phases of the four western cells.

## Limits

The pulse is designed for **command 8** of a single finite input
family. It predicts eventual exhaustion while the source is live.
The observed strip is periodic and the detector moves one site per
tick. This leaves open a detector for an arbitrary source-selected
command, unbounded execution and a stationary receiver on the same
physical orbit. A fixed-width window on this fastest right-moving
ray cannot read information farther west.

## Verification

* [Installation and certificate format](../../../Rule30/QueueDialSoloCheck.lean),
  [exact cyclic checks](../../../Rule30/QueueDialSoloFilm.lean)
* [Orbit](../../../Rule30/QueueDialSoloOrbit.lean),
  [common phases](../../../Rule30/QueueDialSoloTime.lean),
  [four-cell selection](../../../Rule30/QueueDialSoloSelect.lean)
* [Source and taps](../../../Rule30/QueueDialSoloClock.lean),
  [encoding, detector and edits](../../../Rule30/QueueDialSoloResult.lean)
* [Independent replay and literal patterns](queue_dial_solo.py)

```sh
lake build Rule30.QueueDialSoloResult
python3 -m unittest discover -s tests -p 'test_queue_dial_solo.py'
python3 -m research queue_dial_solo --full 110
```

Omit the mask after `--full` to replay all eight periods. The replay
uses direct packed updates after checking a prefix against an
independent full-row runner. The Lean proof checks all cyclic
equations, their wraps, the actual launch and all ordinary ticks.
