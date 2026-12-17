# A stationary alarm that reads through the returning head

Take the ordinary five-rule queue with initial tape `ab0`. The first
command on `110` appends `10000`. Its leading one occupies offset two
of the next queue, then reaches the head at command three. This time
the Rule 30 cell carrying that bit **can still reverse the physical
verdict when it reaches the scheduled head**.

The [machine theorem](../../../Rule30/BobbinCrossingResult.lean) uses a
single fixed detector. It tests sites 0, 1 and 2 for `011` on every
tick. Each input has one finite patch, a common periodic western wall
and a blank east side. Every step after initialization is Rule 30.

| Input | First empty command | Empty launch tick | First stationary 011 |
| --- | ---: | ---: | ---: |
| 00 | 3 | 5,376 | 20,971,776 |
| 01 | 14 | 20,965,632 | 20,971,776 |
| 10 | 9 | 649,984 | 20,971,776 |
| 11 | never | never | never |

## Following the moving cell

The default arrival tick is `T = 20971776`. For any nonnegative integer
`n`, one can choose `T = 20971776 + 8192 n` before preparing the input.
The [patch](../../../Rule30/BobbinCrossingInstall.lean) then starts at
`−368 − 41 T` and has length `406 + 40 T`. Input preparation uses two
literal bits and fixed backgrounds. It needs neither a queue trace nor a
halting decision. The substantial cost of this preparation grows with
the requested delay.

Follow site `t − T` at tick `t`. This ray is exactly
[tap four](../../../Rule30/BobbinCrossingClock.lean) in the binary
queue clock. At tick 131,174 its eastern offsets 4 and 6 carry `¬a`
and `b`. The same two contacts recur every 8,192 ticks. At the last
such visit before arrival, they are the only cells where the full rows
can differ across inputs.

The following [local gates](../../../Rule30/BobbinCrossingGates.lean)
use three adjacent cells beginning at the ray. Each output occupies the
next point on that ray one tick later.

| Ticks after the literal contacts | Three raw inputs | Output |
| ---: | --- | --- |
| 39 | `1, a, b` | NOR |
| 153 | `a, a AND ¬b, 0` | AND |
| 4,135 | `0, a, b` | OR |
| 4,249 | `¬a, a AND ¬b, 0` | NAND |

At tick 131,328 the first AND is also the raw birth tap for inputs 10
and 11. Their decoded newborns both equal one. The physical value is
zero on 10 and one on 11 because the binary reader removes a clock mask.
At their respective phase-three launches, 135,936 and 4,722,432, the
raw values again equal zero and one.

## A causal test

On 11, make **one diagnostic flip** of the ray at any tick from birth
through the head read, inclusive. The raw head turns from one to zero.
At that scheduled time no binary parse with a leading one remains.
The very same change produces the first `011` at tick `T`.
[The proof](../../../Rule30/BobbinCrossingReturn.lean) includes a flip
at the head itself, which was too late in the
[earlier receiver](../reach/README.md). Changes later than the head
read through `T` still reverse the alarm. Ordinary runs have no edits.
These experiments make no assertion that the edited trajectory
represents a second valid source computation.

The [all-tick exclusion](../../../Rule30/BobbinCrossingDetector.lean)
uses the blank eastern exterior, a finite check of the last 37 earlier
windows and a permanent silent lock on 11. The moving difference
of a single flip travels one site east per tick. Its eastern side is
unchanged, so it reaches site zero exactly at `T` and changes `111`
to `011`.

## What remains open

The 11 source queue grows without bound. Its
[timed reader](../../../Rule30/BobbinCrossingSimulation.lean)
selects the next observation from the decoded tape. The three-cell
detector runs independently of that reader. The repeated gates on tap
four use a periodic, bounded set of contacts. Choosing a later arrival
keeps this bit effective beyond any specified source launch at the cost
of a larger patch. This leaves open autonomous reuse of an unbounded
physical queue and general source programming.

## Replay

Run from the repository root.

```sh
python3 -m research.bobbin.crossing.bobbin_crossing 10
python3 -m research.bobbin.crossing.bobbin_crossing 11 --edit 4722432 --literal
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_crossing.py' -v
lake build Rule30.BobbinCrossingResult
```

The [replay](bobbin_crossing.py) advances the exact leading 38 cells.
The default skips complete periods. Use `--literal` to perform every
Rule 30 update through arrival. The [tests](../../../tests/python/bobbin/test_bobbin_crossing.py)
check the input contacts, source dates, gate outputs and alarm windows.
The infinite silence result uses the western-wall proof in Lean.
