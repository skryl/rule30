# A moving pair reads the register before the next visit

On the [two-probe interpreter](TWIN_GATED_BUNDLE_CHAIN_ESCORT.md),
follow two adjacent sites on one path fixed before the input is known.
Every tick t, record the pair with western site

```text
408 − floor(7 t / 15).
```

Take two equal-length strips starting at consecutive genuine clock
lows. These are the clock probe's first low after each departure.
**The strips contain the full new register.** They can be cut short
enough to finish before the next clock low, even on an infinite run.
The last register of a terminating run is readable too.

The [earlier stationary test](TWIN_GATED_BUNDLE_CHAIN_ESCORT_WAKE.md)
uses a bound on the elapsed date to size its windows. Here the two
lengths can be set in advance from just the previous quotient. They
do not depend on the current instruction or the successor. The
decoder receives neither the two dates nor their separation.

There are still two external tasks. The probes select the correct
clock lows. The decoder reconstructs cells from the strips using
unbounded work. The timing bound applies to **collection of the
samples**, with no claim that the inverse runs in real time or
inside Rule 30. This is not an autonomous halt criterion.

## How the pair records motion

For table radix d and frame size G set

```text
W = 181116 G d                 western spatial period
T = 15 (8229 G − 1) d          ticks in one epoch
D = (78 G + 22) d              lag gained per epoch
F = (156 G + 22) d             initial scale
P = 3 D                        scale of later increments
```

An epoch moves the clock low W − T sites west. The pair moves
7 T / 15. Subtraction gives D. At the first clock low for input i
the gap is F i. If the next register is j then the low travels
another 3 j epochs. The gap grows by P j. Every sampling window
begins at phase zero of the same fifteen-tick path.

To recover a gap, start at the pair and work toward the west.
When the path stays put, the next pair's first bit is the new
value at the old center. When the path moves west, the next
pair's second bit supplies that same value. One reverse pass uses

```text
old west = new center XOR (old center OR old east).
```

It recovers the adjacent path one cell west and consumes one
sample. After r passes we have the cell r places west of the start.
On this row the clock low is precisely the farthest discrepancy
with the W-shifted copy to its west. This is why a depth bound N
on the gap requires N + W + 1 pairs. Subtract two recovered gaps
and divide by P. For the input, divide the first gap by F instead.

## A common length set before departure

For current argument j the gap never exceeds 2 P j. Indeed,
every live step of the compiled table more than doubles the
argument. The accumulated earlier increments therefore contribute
less than one more P j. Also 400 P < T.

Suppose j = d q + r. Every possible successor n of this live
argument has the form a q + b with

```text
2 d ≤ a ≤ 21 d,      a < b < 63 d.
```

Set U = 21 d q + 63 d. Then n ≤ U ≤ 32 n. Take N = 2 P U for
**both** windows. This covers both gaps. The samples end after
N + W ticks. Since W ≤ 2 T and 200 N ≤ T U,

```text
N + W ≤ (32 / 200) T n + 2 T < 3 T n.
```

The first window ends strictly before the next clock low. The
second also finishes before its own successor, if there is one.
This includes every visit of the 719-label interpreter. Its W
alone is 930,630,357,143,897,904 cells. The window size remains
unbounded in the register.

## Verification

* [Inverting a moving pair](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagProbe.lean) and
  [locating the discrepancy](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagRead.lean).
* [General speeds after a synchronized start](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagCourse.lean).
  Losing one cell per epoch gives the epoch count itself.
* [Input-independent path](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagPair.lean),
  [exact rates](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagRate.lean) and
  [accumulated distance](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagGrowth.lean).
* [Nonoverlap](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagWindow.lean),
  [arbitrary padding](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagSource.lean) and
  [a bound from the quotient](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagBound.lean).
* [Equal windows on any compiled table](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagEqual.lean)
  and [the fixed interpreter](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagFixed.lean).

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagFixed
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_lag tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_escort_wake
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_lag
```

The native replay checks one smaller table with G = 5, d = 1
and update 3 j + 1 from input zero. Clock lows occur at ticks
0 and 1,851,480. The equal strips each contain 906,817 pairs.
Here the tighter depth 1,236 is known for this test. Independent
AVX-512 forward and inverse runs agreed on every reconstructed
cell in both strips, recovering gaps 0 and 1,236 and arguments
0 and 1. The last observed tick is 2,758,296. This finite check
does not execute the full interpreter.
