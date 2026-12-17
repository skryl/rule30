# A rightward bit that turns, returns and rings a stationary alarm

The ordinary Rule 30 orbit transports one bit to the right at speed
1/10, reverses it, and carries it left at speed 3/5 to a fixed receiver.
The reversal is scheduled by the initial row. No external timing or
updates to the row are required.

## Direct observation

Use `Rule30.FastReturn.trips` with a word whose first bit is b and whose
remaining length is n. The empty word uses b = 0 and n = 0. The 816-site
left period and zero right period are fixed across all n and b. Define

```
S = 1074n + 2275
K = 6n + 10
M = 180n + 379
H = 10K + 20
T = H + 10M = 1860n + 3910
```

* The only initial site changed by b is S, which contains b itself.
  Every site after S+10 may instead be arbitrary, independently of b.
* At tick 10i+2, for 0 ≤ i < K, site S−2+i contains the complement of b.
  In particular S contains the complement at tick 22.
* At tick H+10i, for 0 ≤ i ≤ M, site 6(M−i)+1 contains b.
  At i = n the bit has passed back through S, at tick 70n+120.
* Watch sites −14 through 1 for the word **1100110000101011**.
  For b = 0 there are no hits at any time. For b = 1 the exact set of
  hits is T, T+17, T+34, …, with no earlier hits.

The Lean results are `FastReturn.input`, `independent`, `robust`,
`Flight.outbound`, `Flight.inbound`, `round_trip`, `reports` and
`detects` in `Rule30/RoundTrip.lean`. They describe the same orbit
throughout. `robust` allows any right exterior beyond the payload and
the other `Flight` theorems then apply without changing the controller.

Run `python3 -m research round_trip 1 --noise 7` for an independent replay.
It builds the controller inside the causal cone by the inverse local
rule, then iterates the forward rule and checks all moving samples and
the stationary detector at every tick. For this example the input at
3349 returns at tick 190. The first four reports for 1 occur at 5770,
5787, 5804 and 5821.

## How the controller works

The motion primitive in `Rule30/Motion.lean` specifies the temporal
column at a boundary site j, plus the response one site farther right
when the boundary is low. The latter condition ensures both payload
values use the very same controller. Solving the left-permutive
local equation from right to left constructs an initial half-line that
lands on a prescribed final half-line. Between instructions the
boundary can move either way. A shift to the right drops one known bit
in the inverse construction. A shift to the left inserts a common
prefix. The finite masks in `ReturnMemory` and `FastReturn` certify
these steps even with a fresh unknown exterior bit at every tick.

The right-moving step uses the register in [RIGHT_MEMORY.md](../right_memory/README.md).
The turn uses six ticks with boundary trace 101110, a displacement of
eight sites to the left, then fourteen ticks with trace 11101010000011.
The resulting 13-cell register is one of nine prefixes for 0 or
twenty-two for 1. Each faster return step moves the boundary six sites
left and uses ten ticks with trace 1000110011. At the destination the
register can enter the period-17 stationary latch.

The quietness proof also gives a general result. In
`FastReturn.handoff` assume a row reaches the return receiver at time h
with M ≥ 3h+19 return steps remaining. Only the row at time h is
prescribed. Every earlier tick is quiet, regardless of how that row
was reached. This follows from a period-14 region of the controller.
An arbitrary preimage of a 16-cell word in that region determines
the preceding bit in the previous phase. Iterating backwards costs
sixteen sites of margin per tick. The detector remains inside the
forced region until the handoff. During the return, a separate
column calculation excludes the marker in every phase, including
the last two hops near the latch.

## A second route with a fixed launch site

`ReturnMemory.trips` in `Rule30/ReturnEncoding.lean` starts at the same
origin for every n. It travels 12n+14 sites to the right, turns, then
takes 2n+1 steps of 14 ticks, moving six sites left and negating on
each step. At tick 148n+174 the register is back at its starting
origin with the original logical bit, and remains latched. Its
`round_trip` theorem covers times from arrival onwards. The continuous
quietness theorem above uses the faster return and a variable launch
location to leave enough space for the fixed detector.

The distance and turn time in both constructions are chosen before
launch. These results supply transport and readout. A controller that
chooses when to turn from an unbounded computation is a further problem.
