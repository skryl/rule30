# Reading the ends of two alternating payloads at one site

Choose W and V as in the [alternating relay](../port_alternate/README.md).
Both words are nonempty, V ends in 1, and the |V|-th symbol of WV is 0.
Let m = |W|, n = |V| and P = m + n + 2. With a single periodic program
and a fixed starting row, one port receives **WV, V, WV, V, …**. Changing
the initial bit at −2 exchanges the two lengths forever. A generated bit
controls each subsequent choice.

To read the end of each payload, watch **only site −535**. At each tick t
for which all four samples exist, report if the bits of that column at
t − 4,781, t − 4,680, t − 101 and t are **1, 0, 0, 1**. These are the
same [four readings](../../double_tape_pent/pulse/README.md) for every input, m and n.
There is no test of the clock phase, appendant index or selector.

## Example

With W = 00 and V = 1 the program is (00, 1, 0011, ε, 01). On input
11 the station heads, grouped by round, are 11001, 01100, 11001, ….
The first two head digits are the starting pair. In each round the
signal marks the final high of V, even when other highs occur inside
either word.

| Experiment | First report | Second | Third |
|---|---:|---:|---:|
| Input 11 | 32,298 | 51,996 | 97,958 |
| Input 01 | 19,166 | 65,128 | 84,826 |
| Input 11, reverse site −301 at tick 33,493 | 32,298 | 65,128 | 84,826 |

The first two rows are independent ordinary Rule 30 orbits. The third
changes one bit of the freshly regenerated pair. The commands stay the
same in all three. The next report moves 13,132 ticks, the time it takes
for W to cross the port. In the unedited runs the two successive gaps
of **19,698** and **45,962** ticks alternate forever.

## What sets the report time?

Number the rounds k from zero. The returning selector at turn kP
is the first symbol of a newly written pair. A 1 admits W and a 0
suppresses W. The older 1 then admits V in both cases. The last
symbol of V is consumed on exactly one of two commands.

| Selector | Returned word | Last turn i | Command seen by the final 1 |
|---|---|---|---|
| 0 | V | kP + n + 1 | Pad with m zeros and append 11 |
| 1 | WV | kP + P − 1 | Append 01 |

On the other of those two commands the head is 0. In the short case the
padding occupies the remaining turns. A complete round always lasts P
turns. The *payload* length and end time vary within that round.

The port writes a marker on the last turn i. It is observed at
**6,566i + 6,034** and the same packet arrives at the station 532 ticks
later. The gaps from long to short and short to long are therefore
6,566(P − m) and 6,566(P + m). This works without any bound on the
chosen lengths. On each installed program the two words are fixed.

## How the marker is written

The five-state relay normally reserves label 0 for exhaustion. Here both
inputs stay live, so we can use label 0 for the final 1. Both branches
use the same permutation at the same phase. At phase n + 1 exchange
labels 0 and 3. At phase P − 1 exchange labels 0 and 2. Everywhere
else use the identity. In each physical table undo the current
permutation before the original operation and apply the next one to
its output. This changes the actual commands in the initial row. No
permutation runs in the observer.

A fixed station read treats labels 0, 2 and 3 as high. It recovers every
letter of WV and V in FIFO order. The other relay's empty alarm now
reports a payload end. It cannot be used simultaneously as a halt test
in this encoding.

* [Beacon.reaches and interval](../../../Rule30/DoubleRelayBeacon.lean) show
  when the marker is written and compute the gaps.
* [Beacon.consecutive](../../../Rule30/DoubleRelayBeaconRun.lean) rules out all
  intervening reports on a finite encoding with periodic exteriors.
* [Beacon.sourceBit and editEvents](../../../Rule30/DoubleRelayBeaconEdit.lean)
  prove that changing just site −301 at tick 6,566kP + 663 reverses
  each choice starting at round k. The digit is read back at site 7
  after 5,903 ticks. At every later return the entire region west of
  −2 agrees. For k ≥ 1 this is a bit generated during the computation.
* [Beacon.changed and fifo](../../../Rule30/DoubleRelayBeaconTiming.lean) prove
  the readback and a stronger comparison. Exactly two raw samples per
  affected round change, at 6,566i + 1,253 for the two candidate i
  above. Every other reading, including startup, stays the same.

```sh
lake build Rule30.DoubleRelayBeaconTiming
make orbit_fast preload_fast
python3 -m research double_relay_beacon
python3 -m research double_relay_beacon --edit 1
python3 -m unittest tests.python.double_relay.test_double_relay_beacon
```

The replay simulates a finite light cone. The all-time statements are
Lean proofs. W and V are static templates. The station holds a live
choice and a current digit, so unbounded writable storage remains open.
