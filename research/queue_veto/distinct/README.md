# A generated bit reaches the interior before a later moving read

One fixed Rule 30 circuit combines two cyclic tag heads. The first
reaches an interior site 101 ticks before the second is read. A flip
at this intermediate site can undo a flip at the first head, even
when the second head is independently challenged.

[Lean](../../../Rule30/QueueVetoDistinctResult.lean) proves the following table
on all four jobs, with all eight choices of diagnostic flags per job.
On the four ordinary runs every flag is zero. Rule 30 evolves without
intervention, and detection requires only consecutive zeros at site 2.

| Event | Tick | Site | Value before any diagnostic at this tick |
|---|---:|---:|---|
| Command 4 reads a | 519 | 375,941 | a |
| Interior receipt | 1,826 | 376,133 | a XOR i |
| Command 5 reads b | 1,927 | 377,347 | b |
| Receiver | 11,723 | 375,403 | NOR(a XOR i XOR k, b XOR j) |
| First possible 00 completes | 762,526 | 2 | 0 if the receiver is high |

Flags i, k and j respectively flip the first three listed sites after
the indicated observation. Every high receiver value produces its
first vertical 00 at the stated time. Every low receiver value gives
the exact 11-tick clock forever. All 32 results cover every tick from
initialization. Taking i=k cancels their effect on the verdict.

## The input and the queue

The [same program and four inputs](../both/README.md) give generated
heads a and b. Only (0,0) exhausts, after six commands. All other inputs
enter exact seven-command cycles. The two bits reach the queue by
separate writes on commands 0 or 1 and commands 2 or 3 respectively.

Here the [input](../../../Rule30/QueueVetoDistinctCode.lean) has disjoint groups
of literal sites. Precede a 13-cell data word with the common spacer
`111100110100`. Starting at site 375,417, read the word low bit first.

```text
data(a,b) = 8115 XOR (3200 × a) XOR (260 × b)
```

Changing a flips exactly offsets 7, 10 and 11. Changing b flips exactly
offsets 2 and 8. Every other site is fixed, including the entire
receiver, period-143 western tail and blank eastern tail.
`Distinct.noShortcut` proves that **no single initial site equals the
answer** across these jobs. The common spacer and receiver geometry
were selected by finite search for this table.

## Verification and scope

At tick 7 the [seven moving ranks](../../../Rule30/QueueVetoDistinctTaps.lean)
at offsets 11, 9, 8, 6, 5, 3 and 0 from the moving data origin have
half-periods 1 through 64 in powers of two. The
[compact reader](../../../Rule30/QueueVetoDistinctClock.lean) reads the six
source commands and their write masks. For logical time t before 640
it samples tick 7+t. Thereafter it adds 640 more ticks for a high first
result or 1,280 more for a low one. Both shifts preserve all seven
ranks for all times. The second generated head is therefore read at
the same physical time on every job. This moving reader verifies the
queue interpretation and supplies no instructions to the automaton.

A [series theorem](../../../Rule30/QueueVetoDistinctReceiver.lean) treats any
finite list of sufficiently remote edits, as long as the final edit
and alignment interval fit before the receiver opens. It transfers a
half-line computation to the installed row, including the gaps between
interventions and the infinite future. Here the three intervals end
at ticks 528, 1,826 and 1,936. [Exact kernel
checkpoints](../../../Rule30/QueueVetoDistinctTruth.lean) compute the interior,
second read and final receiver values. The checkpoint proposals are
verified by ordinary Lean reduction.

```bash
lake build Rule30.QueueVetoDistinctResult
PYTHONPATH=. python3 tests/python/queue_veto/test_queue_veto_distinct.py
python3 -m research queue_veto_distinct --full
```

The full native replay checks through tick 762,526 on all 32 installed
trajectories. The infinite claims use the Lean proofs. This is a finite
three-contact experiment. The intermediate receipt is certified at
one tick. An unbounded stream of later writes, a receiver that can
wait indefinitely for an unknown trigger, and a general source
simulation remain open.
