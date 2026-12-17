# Two guarded transfers between changing stations

The 417-cell initial rows from [Forward Broadcast](../broadcast/README.md)
have pairs of communicating stations at arbitrarily large separations.
Every station repeats its own operation and serves as a sender to
sufficiently distant stations. The first received bit controls whether
the second track is open. The gate reverses on every visit.

At a receiver both commands are brought to adjacent cells A and B.
Each command then selects C or D to toggle. The second write starts
from the actual pair left by the first. C returns unchanged at the
next load and chooses between D and E. The address for this last
write changes after one or two visits on the original finite row.

**The remaining limitation is synchronization.** Every receiver visit
samples the same phase of the lower sender's clock. The transmitted
values at those instants repeat, even though the sender changes on
intervening visits. The receiver's gate, payload and choices can
change. This gives no arbitrary changing stream from below or
instruction that moves freely between registers.

## Physical tracks

Use ray `j` for ordinary cell `t-j` at tick `t`. The forward update is

```text
x'[j] = x[j] XOR (x[j-1] OR x[j-2]).
```

Take the clock origin after the home writes and the finite alignment
delay, at tick `26 + 5376 + 8*message`. The reference front starts
at ray `f` and advances two rays per tick. On it, the tracks 29 and
400 rays behind the edge have a zero immediately ahead of them at
every phase. Their values over 16 phases are

| Lag | Track | Guard lag | Guard |
| --- | --- | --- | --- |
| 29 | `1101001011010010` | 28 | always zero |
| 400 | `0000011011111001` | 399 | always zero |

The clock of a station restores the prefix through its ray `d`, just
below A at `d+1`. Thus up to that cut the same two waveforms and
guards recur. The odd track crosses either A or B at offset 16 after
contact. The even track crosses A at 201 or B at 202. Which track
carries which command depends on the parity of the station.

Consider either crossing from the earlier station to the later one.
Let `u` be its actual value at the earlier write, `j` the destination
and `v` its old bit just before the later write. The incoming bit at
`j-2` equals `u XOR sign`, with the sign fixed by the two wave phases.
Let `g` be the actual intervening bit at `j-1`. Then

```text
received = v XOR (g OR (u XOR sign)).
```

The test for influence reverses only the earlier bit at its write.
All higher rays still agree. The leading changed bit advances by two
on every intervening tick because each intermediate guard is zero.
At the last step the received bit changes exactly when `g=0`.

* On the A track the final guard is zero.
* On the B track it is A at the tick before the B write. It equals
  the A command on this visit XOR a fixed sign. Its initial value is
  zero on the original row, then it alternates forever. The equivalent
  relation to the preceding visit's A command also holds when B arrives
  earlier than A on the same visit. Reversing just A at its write
  reverses this next gate.

These separate comparison runs test causality. The ordinary program
performs none of the diagnostic edits. In particular the proof does
not assume that changing a sender in flight leaves the whole later
instruction sequence intact.

## Two addressed writes and a readback

For each of the 32 contact phases and 16 return maps the checked
schedule supplies six dates and six fixed bits. At the common load
`a` and `b` are signed copies of the two arrivals. Write `mu` for the
bit telling whether C reverses after two periods. Then

```text
first  = a XOR left
second = b XOR (a AND NOT(mu XOR flip)) XOR right
```

A true choice toggles C while preserving D. A false choice toggles D
while preserving C. After the first write the loaded A and B are
still present. At close and again at the next load the triple is

```text
(NOT a, b XOR flip, c XOR first XOR second).
```

In particular the final C is reloaded verbatim. On the following visit
it selects D or E up to a fixed sign. The D/E observation interval
can overlap the C/D intervals on that visit. No independent restoration
of D and E across a whole period is assumed.

The first command reverses on every visit. The second reverses exactly
when `mu=0`. An isolated B edit *after* the first write leaves both
payloads untouched at the edit. It reverses the second command forever
while preserving the first, and reverses the D/E choice on visits
1, 3, 5 and so on. For one selected receiver a finite preparation can
set both first choices, both C/D data bits and E independently. All
incoming links from earlier stations survive that preparation.

## Verification

[ForwardLanes.lean](../../../Rule30/ForwardLanes.lean) gives the physical
`growing` and `initialized` theorems. For indices `i+t+1 ≤ j` with
`t ≥ 2`, station `j` is at least `t` rays farther than station `i`.
Every receiver visit coincides with a sender visit. The whole suffix
has the lossless representation from [Forward Switch](../switch/README.md).

* [Signal](../../../Rule30/ForwardLanesSignal.lean), [Gate](../../../Rule30/ForwardLanesGate.lean)
  and [Link](../../../Rule30/ForwardLanesLink.lean) prove propagation, clock
  alignment, conditional reception and the synchronized phase limit.
* [Table](../../../Rule30/ForwardLanesTable.lean), [Pair](../../../Rule30/ForwardLanesPair.lean)
  and [Cycle](../../../Rule30/ForwardLanesCycle.lean) check and iterate both
  writes. [Edit](../../../Rule30/ForwardLanesEdit.lean) proves the alternating
  influence of a B edit over all future visits.

Two additional small examples simulate the full gaps. The sender at
ray 65 operates every 4,096 ticks. The receiver at 71 or 73 operates
every 32,768 ticks. With the original data the first nearby example
chooses D, E, E, D, D. The second chooses D, E, D, E, D. These finite
tests use separately searched local dates. At long distances the
numerical replay tests a single passage and a specified return mode.
The actual distant first-difference indices and periods come from
the proof, with no assumption that they are practical to calculate.

```sh
python3 -m research forward_lanes --short 1 --native
python3 -m research forward_lanes --gap 65 --mode 12 --native
python3 -m unittest discover -s tests -p test_forward_lanes.py
g++ -std=c++17 -O3 -march=native tests/native/forward_lanes_replay.cpp -o /tmp/lanes
/tmp/lanes
```

The independent C++ replay checks 32 long gaps and 128 single-site
comparisons, the 512 schedules with all five-bit inputs and possible
D/E continuations, and 2,112 small sender visits with 320 receiver
visits. The Python tests independently recover all 512 schedules.
