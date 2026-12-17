# Two independent tests in 4,444 ticks

One physical trit has two live labels and a halt label. Each
instruction may choose **any** of the 6,561 tables taking a live
label and two independent yes/no flags to a new trit. The input
compiler never sees the current label. Each of the nine payload
commands depends on **at most one** flag. The first two commands
are always `11`. All commands last 404 ticks. The live trit returns
to sites −2 and 7, and the stationary detector checks sites −407
through 19 on every tick.

| Quantity | [Three maps](../three_pair/README.md) | Short encoding |
| --- | ---: | ---: |
| Payload commands | 21 | 9 |
| Total commands | 23 | 11 |
| Rule 30 ticks per instruction | 9,292 | 4,444 |
| Extra patch sites per instruction | 95,243 | 45,551 |

Both use the same physical keys, initial packet, terminal erasure
and 427-site detector. [Short.Ready.exact](../../../Rule30/DoubleTapeThreeShortPhysical.lean)
characterizes the entire detector history, including every intervening
tick and the infinite future after erasure. [Short.agree](../../../Rule30/DoubleTapeThreeShortPhysical.lean)
proves that the instruction labels coincide through the first hit.
The two encodings can use different continuations after hitting.

## The finite search

[The generator](double_tape_three_short.py) starts with four copies of
the ordered pair (0,1), one per flag combination. A command chooses X or
Y and two keys from {0,1,2}, one per value of its chosen flag. The
choice of which flag to read depends only on the table and slot.
For each flag combination, apply the selected key to both live outputs.

The search also remembers the four flags indicating where the last
key was 1. It starts with all four flags set. A new 1 at a set flag
would create an extra `11` marker. Discard that candidate. Keep one
prefix per resulting table and four flags at each depth. Future choices
depend only on this information. Only the all-clear final mask may
precede the next delimiter.

| Payload length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Reachable tables | 6 | 23 | 212 | 1,061 | 2,705 | 4,975 | 6,265 | 6,537 | 6,561 |

These are exhaustive **Python search counts** for the specified key
and delimiter rules. The Lean proof establishes sufficiency of nine
payload keys. It does not certify the smaller search counts or give
a lower bound for other encodings.

## How Lean checks the result

Index the tables by their eight base-three digits. In order, the
inputs are the binary triples (X flag, Y flag, label), with the
first output in the least significant position. Each of nine
positions has five bit planes, representing its flag choice and
two possible ternary keys. Bit i belongs to table i.

* [Lane.transition and Op.physical](../../../Rule30/DoubleTapeThreeShortLane.lean)
  prove that bitwise operations on the planes perform exactly the
  intended single-flag lookup and physical key transition.
* [stripeAt](../../../Rule30/DoubleTapeThreeShortPlane.lean) identifies the
  pattern of each output digit across all 6,561 tables.
* [outputs and clean](../../../Rule30/DoubleTapeThreeShortCheck.lean) check
  the [generated planes](../../../Rule30/DoubleTapeThreeShortBook.lean) against
  those patterns by kernel reduction. A wrong routing bit that breaks
  a transition or inserts an extra marker fails these checks.
* [correct and independent](../../../Rule30/DoubleTapeThreeShortWord.lean)
  recover correctness and flag separation for every table. The
  [clock proof](../../../Rule30/DoubleTapeThreeShortClock.lean) concatenates
  arbitrary tables and adds the final stop.

## A two-counter program

Every [affine layout](../../two/affine/README.md) now has the shorter
[simulation](../../../Rule30/TwoAffineBrief.lean). Write N = (max(A,B)+3)D
for the same horizon as before, where D is the number of phases.
The patch length is 16,662 + 45,551N. [Rel.by_tick](../../../Rule30/TwoAffineBriefTime.lean)
proves that a report has occurred by tick t precisely when the
ordinary source is stopped after floor(t/4444) instructions.

In the 13-label example, starting with X = 0 and Y = 1 gives a
1,109,886-site input and a first hit at tick 13,332. Clearing
site −2 selects the other program entry and makes the detector
silent forever. `Trial.intervention` proves the same change whenever
1 ≤ Y ≤ X+1. The bank updates still follow a fixed schedule.

```sh
lake build Rule30.TwoAffineBriefTime
make preload_fast
python3 -m research double_tape_three_short --book /tmp/ShortBook.lean --replay 0 1
cmp /tmp/ShortBook.lean Rule30/DoubleTapeThreeShortBook.lean
python3 -m research two_affine_find 6 --short --lean > /tmp/FoundShort.lean
lake env lean /tmp/FoundShort.lean
python3 -m unittest tests.python.double_tape.test_double_tape_three_short tests.python.two.test_two_affine_find
```
