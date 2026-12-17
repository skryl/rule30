# Parallel half-adders with exact four-cell alarms

Give Rule 30 any finite list of triples `ABC`. A raw cell writes
`A XOR B`. Its next update with two neighboring cells gives
`C XOR (A AND B)`. Setting C to zero gives a sum and a carry on
successive ticks. With C free, the operation on the target is a
controlled toggle. Two fixed local detectors report exactly the
high targets, with **no other reports at any date**.

* A continuously moving detector visits the gates once in order.
* A second detector jumps and visits each gate infinitely often.

Both paths depend on time alone. The tests use four raw cells and
never control the evolution. No sums, carries or future events are
supplied to the seed.

## Try it

```sh
python3 -m research penta_toll_swift_wake_ruler 110 110 --through 6200 --flip-sum 0
python3 -m research penta_toll_swift_wake_ruler 010 110 --visit 3
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_ruler.py' -v
```

The table uses the proved return of the first two generated rows.
`--through` actually evolves every tick in the part of the right
edge needed by either path. `--flip-sum` adds a separate diagnostic
run reversing one generated bit at tick 1. The unit tests include
independent full light cones through tick 6,150.

For an uninterrupted replay through the second gate use
`--through 8388610`. The repeated detector prints 2,049 dates on
the first input.

| Input | First report | Continuous reports through 8,388,610 | Repeated report count |
| --- | ---: | --- | ---: |
| `110 110` | 2,050 | 2,050 and 8,388,610 | 2,049 |
| `010 110` | 8,388,610 | 8,388,610 | 1 |
| `110 110` with first sum reversed | 8,388,610 | 8,388,610 | 1 |

## Which cell makes the decision?

Read the initial row from site 0 toward the west. Each packet is
`10000000BA1C`. All other cells are zero. Number the packets from
zero and put `k = 12i + 11` for packet i. At tick t, lag r means
physical site `t−r`.

| Tick | Lag k−2 | Lag k−1 | Lag k |
| --- | --- | --- | --- |
| 0 | A | 1 | C |
| 1 | A XOR B | NOT (A OR B) | NOT C |
| 2 | A | 1 | C XOR (A AND B) |

The [two-tick calculation](../../../Rule30/PentaTollSwiftWakeRuler.lean)
is local. At lag k, Rule 30 takes the left neighbor from lag k
on the previous row, then XORs it with the OR of the other two.
The sum participates in this OR.

When B is high, changing the A literal changes **only that sum cell
in the entire first row**. The adjacent ones block every other path
from A. The resulting orbit therefore agrees at all future dates
with the separate diagnostic reversing the sum at tick 1. When B is
low, changing A never affects either detector. See
[the single-cell proof](../../../Rule30/PentaTollSwiftWakeRulerInput.lean)
and [the exact difference set](../../../Rule30/PentaTollSwiftWakeRulerEffect.lean).

The example extends to any i < j. Start with j copies of `010`
followed by `110`. Reversing the generated sum of lane i moves the
first report from lane j to lane i. This can change the time by
[an arbitrarily large interval](../../../Rule30/PentaTollSwiftWakeRulerDelay.lean).

## Two paths, one first report

The first visit of lane i is at tick `2^k + 2`. In the frame moving
east one site per tick, all cells through lag k return after `2^k`
ticks. The two generating rows therefore recur at every visit,
including all four detector cells. This follows by doubling the
return time for each extra western cell. The western exterior cannot
influence these cells in this frame.

**Continuous path.** Start at `x(t) = t` for the first three dates.
For t > 2 use `x(t) = t − floor(log₂(t−2))`. The path advances one
site or stays put. Compare offsets 0 and 6 relative to the current
position with offsets 6 and 8 relative to the previous position.
The four bits must read `1001` in that order.

At any step moving one site east the previous 0 and 1 force the
current offset 6 to be 1 by Rule 30. The pattern is thus impossible
on every such step. At a hold, the two-row pattern picks out exactly
the high gate positions. The detector need not check its own speed.
See [the motion](../../../Rule30/PentaTollSwiftWakeRulerGlide.lean),
[the pattern](../../../Rule30/PentaTollSwiftWakeRulerWindow.lean)
and [the complete signal](../../../Rule30/PentaTollSwiftWakeRulerSmooth.lean).

**Repeated path.** Start just outside the right edge at `x(t) = t+1`
for the first three dates. Then use `x(t) = t − ν₂(t−2)`, where ν₂
counts trailing zero bits. Check offsets 0, 5, 6 and 7 on the same
row for `1001`. A high lane reports exactly at
`2^k (2m+1) + 2` for every nonnegative m. There are no reports at
other lags, including the packet boundaries and the blank exterior.
See [the spatial test](../../../Rule30/PentaTollSwiftWakeRulerMark.lean),
[the path](../../../Rule30/PentaTollSwiftWakeRulerPath.lean) and
[the all-date proof](../../../Rule30/PentaTollSwiftWakeRulerAlarm.lean).

Every lane has its [three generating bits](../../../Rule30/PentaTollSwiftWakeRulerReturn.lean)
again before each return. Reversing the sum just once before any
visit changes **all subsequent answers at that lane**, starting at
the visit itself, exactly when A or B is high. For this
[later diagnostic](../../../Rule30/PentaTollSwiftWakeRulerChange.lean)
there is no claim about the other lanes.

An array of n packets has an ordered subsequence of visits in every
block of length `2^(12n)`. The jumping path also has intervening
returns. A continuous path with steps at most one cannot repeatedly
visit two distinct fixed lags behind this front, since its lag can
never decrease. See [the ordered visits and speed limit](../../../Rule30/PentaTollSwiftWakeRulerSweep.lean).

## Scope

This gives an arbitrary finite number of independent gates. Each
high report detects a mismatch between C and the AND of A and B.
With all targets initially low, the question is whether two bit
vectors have a common one. The input fixes the number of lanes.
Returns restore the same gate inputs. The construction does not yet
route one gate's target to another gate, grow a queue on one run
or recognize the halt of a universal program.
