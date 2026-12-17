# Octet keeps eight live admissions in one packet

Octet writes a new bit every **10 ordinary Rule 30 ticks**. The last
eight bits are simultaneously recoverable from a 50-cell window on
one row. Four of those bits have direct taps. The newly written bit
also reappears at its **original physical site 24 ticks later**, after
two more writes.

The writer moves eight sites west per turn. Each admission gets its
own same-site echo. A single fixed receiver for the entire stream is
still missing.

## Follow one admission

At turn `k`, set `s = −8k` and `t = 10k`. Let `A[k]` be the bit at
site `s` on tick `t`. The initial pin is `A[0]`. All later pins are
produced by Rule 30.

| Tick | Physical position | Value |
| --- | --- | --- |
| t | s | A[k] |
| t + 10 | s − 6 | A[k] |
| t + 20 | s − 2 | A[k] |
| t + 24 | **s** | A[k] |
| t + 30 | s − 5 | NOT A[k] |
| t + 33 | s − 2 | A[k] |
| t + 70 | s − 56 through s − 7 | Local decoder recovers A[k] as the oldest of eight |

For example, the eighth generated bit is written on tick 80 at site
−64. The following two writes occur on ticks 90 and 100 farther west.
At tick 104 the original site −64 again carries the eighth bit. Tick 113
gives another copy at −66. Tick 150 has a packet containing bits 8
through 15.

## What writes the next bit

On tick `t` the 18 cells immediately west of the packet hold the
integer `98856 + mask[k]`, with the low bit first. The mask stream is
preset. The actual gate is

```text
A[k+1] = A[k] XOR mask[k]
```

The same western program works for either starting pin. Only initial
site 0 changes. Opposite starting pins give opposite results on every
turn. To prescribe a particular pin sequence, start with its first
bit and set each mask to the XOR of consecutive desired bits. The
[regression test](../../../tests/python/forward_loom/test_forward_loom_octet.py) visits every
possible byte in 256 successive windows of one 2,630-tick trajectory.
All eight slots in each such window come from actual writes.

A separate causal check replaces a single pin after it is sampled.
All seven older bits survive and stay in order until their ordinary
departure. Inverting that one pin inverts every subsequent admission
under the same masks. The 24-tick and 33-tick echoes follow the new
value. No edits occur during normal execution.

## Reading a row

The current 50 sites begin at `s`. Read offsets 0, 2, 14 and 19,
inverting the last, for the newest four bits in descending order of
recency. The older four come from a fixed local lookup. It takes a
single snapshot. It needs neither the previous rows nor the masks.

There are 488 reachable packets in 244 pairs. The two members of a
pair differ only at offset 0. The higher 49 cells identify a pair
and thereby its seven older admissions. For every pair, either pin,
either command and **all four possible eastern two-cell continuations**,
the Lean kernel checks the entire next packet. Cells farther east
are outside the dependence cone for that turn. The western-control
proof is separate and covers every later command.

## Replay and verification

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_octet
python3 -m research forward_loom_octet --flip 8
python3 -m unittest discover -s tests -p test_forward_loom_octet.py
lake build Rule30.ForwardLoomOctetPeriod
```

The simulator uses one ordinary light cone. In the diagnostic, the
eight-slot display comes from the raw sample just before the change.
The held column shows the bit that continues into the next turn.
A dash means the echo lies beyond the requested run. The same module
reconstructs all three packed Lean tables from the initial packet and
the two raw commands.

| Lean file | Verified statements |
| --- | --- |
| [Words](../../../Rule30/ForwardLoomOctetWords.lean) | Command protection, all packet transitions, history update, direct taps |
| [Read](../../../Rule30/ForwardLoomOctetRead.lean) | Unique local decoding, pin replacement, intermediate tick samples |
| [Run](../../../Rule30/ForwardLoomOctetRun.lean) | One initial control tape and execution for arbitrary duration |
| [Queue](../../../Rule30/ForwardLoomOctetQueue.lean) | `Station.eight`, `Station.four`, `Station.returned`, `independent`, `stored` |
| [Edit](../../../Rule30/ForwardLoomOctetEdit.lean) | `Station.retained`, `Station.replayed`, `Station.propagates` |
| [Period](../../../Rule30/ForwardLoomOctetPeriod.lean) | `Repeats.west`, `east`, `onlySwitch` |

The namespace is `Rule30.ForwardLoom.Octet`. Every eventually periodic
mask stream admits an eventually periodic west and a blank east, common
to both initial pins. The western period may vary with the stream.
The replay supplies just the prefix needed for its requested turns.

This receiver has finite capacity. The admission gate uses the most
recent pin. [A second circuit](../octet_gates/README.md) makes the
oldest live bit participate in a physical NAND with a newer one. Using
that output to issue a further admission remains open. There is no
intrinsic halt detector here.
