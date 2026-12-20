# A physical zero test with continuation

Suppose a pulse reaches a period-34 ray j after 34K ticks, with
K an arbitrary natural number. The eastern edge has the effective
period-34 idle pairs before that arrival. A 738-cell receiver
loaded immediately west of j compares K with zero.

| Incoming event | Outgoing state at ray j−738 | First output time | Sampled bit at tick 1040 |
|---|---|---:|---:|
| Low pulse now | low | 540 | 1 |
| First 34 ticks idle | high | 552 | 0 |

In the second case the receiver needs **no information after tick 33**.
The delayed input can be arbitrarily late or never arrive. Both branches
have the same initial western strip. The low/high distinction survives
into a standard read section that supplies an actual control cell at
site j−373, on a single clock shared by both cases.

The period-34 field is the concatenation of three 246-cell motifs.
Two adjacent bits at offsets 730 and 731 in that 738-cell block are
inverted before the run. The early branch evolves these cells with
the incoming low prefix. The late branch follows the idle boundary
for 34 steps, then discards every eastern constraint. Both six-bit
suffix certificates check arbitrary eastern continuations. See
[the receiver](../../../Rule30/HiddenFollowDeadline.lean),
[the proof generator](hidden_tile_follow_deadline_proof.py) and
[the open-boundary proof](../../../Rule30/HiddenFollowDeadlineRun.lean).

## Feeding one result into the next count

A [block](../../../Rule30/HiddenFollowDeadlineBlock.lean) takes d from the
previous test, applies an arbitrary unary operation q and reads n fresh
multiplexer slots. A slot (s,x,y) has value x when s is zero and y when
s is one. The two conditional products are evaluated by the physical
commands. The installer uses separate fields for s and the alternatives.

The block generates the next delay in units of 34 ticks.

```text
K = [q(d) is false] + number of false selected slots
d_next = [K = 0]
```

The next receiver starts on a fixed schedule, even if K is large.

* A block occupies `9426 + 11472 n` initial sites.
* Its successor starts after `7086 + 8650 n` ticks, shifted
  `2340 + 2822 n` sites west.
* The next control is sampled 1040 ticks after that start.

[The installer](../../../Rule30/HiddenFollowDeadlineTape.lean) works
backwards from the desired next block with the common effective clock.
A block's inversion uses its slot count and the desired downstream row.
It has no incoming d or computed K argument. The entire list of blocks
is installed once. [The program theorem](../../../Rule30/HiddenFollowDeadlineProgram.lean)
proves each intermediate reading and the final stationary alarm for all
ticks. The western background is the checkerboard and the eastern
background is zero. [The intervention theorem](../../../Rule30/HiddenFollowDeadlineDiagnostic.lean)
proves that replacing just one live control changes the subsequent
program and alarm exactly as if the suffix had started on that value.

The count is consumed at each comparison. This shows repeated zero tests
of unbounded input-dependent delays. Preserving a nonzero counter for
later decrements, generating fresh operands from writable storage and
repeating the code on a fixed periodic background remain open.

## Replay

The command line uses equality slots. `N,0,0` inverts the incoming bit
and requires the two one-bit strings to agree. The short run checks the
live cells and decision. The last run also builds the 193-cell alarm.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_deadline 1 H,10,01 N,0,0
python -m research.hidden_tile.follow.hidden_tile_follow_deadline 1 H,10,01 N,0,0 --flip 1
python -m research.hidden_tile.follow.hidden_tile_follow_deadline 1 H,, --alarm
```

The first run detects two mismatches, supplies zero to the second block
and ends with one. The second run changes the later control after its
readout and ends with zero. The short AVX-512 replay of the one-block
alarm checks the marker at tick 548592 and its two neighbors.
