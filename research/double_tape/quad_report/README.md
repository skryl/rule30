# A fixed terminal detector for four live states

The [four-state station](../quad/README.md) now accepts a finite
program between **one period-101 left tail and a blank right tail**.
Run successive devices back to back. The length, commands and decoder
may change on every pass. Use at most 81 payload commands on each
pass. There is no limit on the number of passes.

Check the same 9,698 cells at sites −9698 through −1 at every
ordinary tick, from tick zero onward. The word matches exactly once
if the last result is state 0 and never otherwise. For n payloads of
costs Dᵢ the only possible match time is

```
T = 3330 + Σᵢ (3330 + 73 Dᵢ)
```

The extra 3,330 ticks occur once, at the end. All intermediate returns,
including returns to state 0, are silent. The station can retain all
four states until the final read. The tested function can be changed
by composing the last decoder with a map into {0,1}.

## Small example

Run the cycle (1,2,3,0), then the transposition (1,0,2,3). The
entries in each tuple are images of states 0,1,2,3 in order.

| Tick 0 | Tick 3330 | Tick 6660 | Stationary hit |
|---|---|---|---|
| 0 | 1 | 0 | 9990 |
| 1 | 2 | 2 | never |
| 2 | 3 | 3 | never |
| 3 | 0 | 1 | never |

The first and last rows differ at just site −2 initially. Their
lower program and both infinite tails agree. Run
`python3 -m research double_tape_quad_report` to reconstruct the patches and
replay all four examples through 404 ticks past erasure. The [tests](../../../tests/python/double_tape/test_double_tape_quad_report.py)
also exercise an 81-command pass.

## Why no intermediate tick can match

1. [Seal.fixed](../../../Rule30/DoubleTapeSeal.lean) identifies 285 raw
   sites below each controller opening. It verifies a proposed
   initial word by evolving it forward through 15 commands and
   uses uniqueness of the predecessor tape under each command.
   This works for every upper state and lower continuation.
2. The fixed detector is an existing [trit delimiter](../../../Rule30/DoubleTapeThreeSafe.lean).
   A match forces the first 24 trit cards, each lasting 404 ticks.
   [Seal.absent](../../../Rule30/DoubleTapeSealGap.lean) proves that a trit
   stream cannot exhibit the controller prefix at any of the 404
   offsets. Through tick 134 an unaffected stripe suffices. Through
   tick 270 the protected moving background supplies a second stripe.
   For the remaining offsets evolve part of the prefix forward to
   contradict the next trit card.
3. [Seal.away](../../../Rule30/DoubleTapeSealEnd.lean) therefore excludes a
   controller opening up to 23 × 404 = 9,292 ticks after a hit. Every
   tick before the last projection has such an opening within reach.
   Even the longest allowed pass takes just 9,243 ticks.
4. The [closing projection](../../../Rule30/DoubleTapeQuadReport.lean) sends
   the last state to trit 0 if zero and trit 1 otherwise. The initial
   trit delimiter excludes hits inside that projection. After the
   delimiter the terminal card sends the marker away, making any
   later report impossible. [Report.exact_time](../../../Rule30/DoubleTapeQuadReportRun.lean)
   combines all these intervals.

## Encoding and limits

At t = T + 9696 the row has reached the erasing card. The earlier
[stock inversion](../../../Rule30/DoubleTapeThreeReportStock.lean) then
fixes every initial cell below
`10t − 101 floor((t+304)/5) − 44`. Everything from site 33 east
is blank. [Report.physical and Report.output](../../../Rule30/DoubleTapeQuadReportCode.lean)
give the input encoding and all-time detector for any family of
finite programs, including empty ones. The patch length is linear
in the total time.

This construction requires a supplied end of the program. For
repeated observations of a four-state controller see the
[continuous readout](../quad_watch/README.md). Neither result
constructs an unbounded writable two-counter store.
