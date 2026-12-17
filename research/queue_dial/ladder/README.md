# Repeated full generations before a live or terminal read

[Square](../square/README.md) has two productive and two terminating
examples. Keep its cyclic tag program `(10, 0)` fixed. For any depth
`n+1`, Ladder executes that many **whole generations** before it reaches
one of the Square tapes. A stationary pattern on the Rule 30 row
eventually appears exactly on the terminating branch. The productive
branch continues indefinitely, with no alarm at any ordinary tick.

## What repeats

Let `B = 10`, `u₀ = 0` and `uᵢ₊₁ = uᵢ B uᵢ`. One full pass over
`0100` appends `0`, and a pass over `10` appends `10`. Both return to
phase zero. By concatenation, processing `uᵢ₊₁` appends precisely
`uᵢ` after any unprocessed suffix.

| Input bit | One generation | Final Square tape | Two commands later | Thereafter |
| --- | --- | --- | --- | --- |
| 0 | `uᵢ₊₁ B → uᵢ B` | `010` | `00` | `0 → ε` |
| 1 | `uᵢ₊₁ uᵢ₊₁ B → uᵢ uᵢ B` | `0010` | `10` | `010 → 10 → …` |

For bit zero only, prepend as many zeros as the sum of the lengths
of `u₁` through `uₙ₊₁`. This even prefix is discarded and equalizes
the command count. The final comparison is at command
`K = 24·2ⁿ − 12 − 2n`, starting at command zero. Every preceding
generation replaces its entire input. The bit to be read is now
the head of `00` or `10`. The **whole tape** `00` is an exact stop
certificate on this family, since it always empties in two deletions.
It is absent on earlier commands and throughout the productive run.

## What the Rule 30 row does

Ladder reuses the Copper Flag transmitter and its 527-cell stationary
pattern. The last high cell of the transmitter header and the next
two zeros hold Square's appendants. For each depth the two initial
patches between fixed backgrounds differ at one site. The encoder
copies the second tape bit to that pin. It recovers the depth from
the count of ones. It does not execute the source program to do so.

At command K both moving heads are physically at site 31, at the
same ordinary tick T. The pin value agrees with the head of the
unique parsed tape. At T+72 the pattern occurs for the first time on
the terminating branch. On the productive branch the transmitter
locks. A diagnostic copy with only site 31 flipped at T loses the
old head parse and exchanges the responses through T+72. The real
runs have no edits or timing input.

**Limits.** This is a prepared return. For each depth, the elapsed
strobe counts `e₀,e₁` are computed from the two known checkpoint
tapes and the starting words. The strides are `128·p·e₁` and
`128·p·e₀` for a common odd p making `1+p·e₀·e₁` divisible by
`2^(K+701)`. The setup occupies 128 ticks. The two parses thus use
different strides. The physical pin already carries the input bit
and returns it. This does not show how to route a new decision
whose value and date were unknown to the layout. The report is
before the last singleton command, in contrast to Square's report
after exhaustion. The result gives no detector for arbitrary programs.

## Verification

* [Ladder](../../../Rule30/QueueDialLadder.lean) proves the substitution law.
  [Source](../../../Rule30/QueueDialLadderSource.lean) establishes every round,
  the first certificate, actual exhaustion and the productive cycle.
* [Clock](../../../Rule30/QueueDialLadderClock.lean) gives every live Binary
  move, synchronization, tap value and diagnostic parse exclusion.
  [Encode](../../../Rule30/QueueDialLadderEncode.lean) proves finite installation.
* [Result](../../../Rule30/QueueDialLadderResult.lean) proves the simulation
  up to `00`, first report, permanent live silence and equivalence to
  eventual source exhaustion.

Run `lake build Rule30.QueueDialLadderResult` and
`python3 -m research queue_dial_ladder`. The replay checks successive source
generations and calibration, recomputes the depth-one anchor tap
over 1,048,576 moving ticks and checks the two terminal cones and
their diagnostic copies. It does not iterate the full preset.
The depth-one contact time already has 751 binary digits.
