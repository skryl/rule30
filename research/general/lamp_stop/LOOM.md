# A streamed pass with an independent receiver

This version removes the [fitted plate's initial answer leak](SPOOL.md).
For any design depth and any binary input, a single Rule 30 orbit
presents the cyclic-tag phase and all raw tape bits of its first
cross-lane epoch. A stationary, continuously observed detector gives
one pulse every 17 ticks for phase 4 and stays silent forever for
phase 0. Both outcomes allow exponentially many mixed words.

**The detector reports phase.** It does not generally report tape
exhaustion. The tape is a stream of slots observed on different rows.
No mechanism here recirculates the emitted tape for unbounded further
epochs. The number of command packets is set at initialization.

## Source and layout

The [Track source](../../../Rule30/TrackSpoolDepth.lean) starts at
phase 4. For each bit b use `2^d` copies of the pair `0b`. Each letter
is an eight-bit record, X0 = `10000000` or X1 = `01000000`. The
[main theorem](../../../Rule30/LampStopLoomResult.lean) identifies
the streamed result with **epoch 2d + 4** of literal eight-appendant
cyclic-tag execution. It makes no claim about streaming every
intermediate epoch on this orbit.

Let N = `2^(2d+1)`. Each input letter independently selects N groups
of eight [trit packets](../trit_latch/README.md). Start in register
state 1. The commands in execution order are

| Letter | Ordinary group | Last group |
| --- | --- | --- |
| 0 | 00000000 | 00000201 |
| 1 | 10001010 | 10001010 |

Here 0 swaps states 0 and 1, 1 swaps 1 and 2, and 2 maps
`(0,1,2)` to `(1,2,1)`. Ordinary groups return to the incoming bit p.
A last group for letter zero flips it. [Loom.act and
Loom.update](../../../Rule30/LampStopLoom.lean) verify the transitions.

For L letters there are m = 8NL packets. With T = 216m, the whole
half-line at and west of site −T is identical across all words of this
length. Both tails have fixed periods, 816 on the left and one on
the right. Every other initial cell depends on at most one input letter.
More strongly, for *any* word and *any* set of fewer than L probed
initial cells, a different word of equal length preserves every probe
and gives the opposite eventual alarm. This follows from the disjoint
letter blocks in [Loom.probes](../../../Rule30/LampStopLoomSites.lean).

## Which cells supply the tape?

The checkpoint after command k is at tick 216k, with the register
beginning at j = 1 + 110(m − k). Each group has six fixed slots.

| Commands within group | Candidate letters | When present |
| --- | --- | --- |
| 1, 2, 3, 4 | X0 X1 X0 X1 | p = 1 and b = 1 |
| 5 | X0 | p = 0 and b = 1 |
| 7 | X0 | p = 0 and b = 0 in the last group |

For X0 start at j + 1 and take eight cells in steps of 14 westward.
For X1 start at j + 14, then take the first seven cells of the X0
pattern. An entirely zero slot is vacant. These positions are determined
in advance. The stream reader never consults p or b. The final phase is
read directly at site 9 at T, high for phase 4. [LoomTrace](../../../Rule30/LampStopLoomTrace.lean)
checks the positions against physical packets and registers.
[LoomTape](../../../Rule30/LampStopLoomTape.lean) proves the exact tape.

## Stationary signal and causal check

Watch sites −6 through 1 continuously for `00101011`. For an even
number of zero letters, the first hit is at T + 21 and hits recur
every 17 ticks. For odd counts there is never a hit.

At T and T + 1, site 7 is low. At T + 2 it holds the complement of
the phase bit just read at site 9. On a separate copy change just
that newly generated bit. Every streamed record and the final phase
have already been observed. The edit reverses the entire pulse train,
including permanent silence on the originally positive branch. See
[the local gate](../../../Rule30/LampStopLoomGate.lean) and
[the all-time comparison](../../../Rule30/LampStopLoomEdit.lean).

| Input, depth zero | Raw output bits | Phase | First three pulses | After single change |
| --- | --- | --- | --- | --- |
| 01011 | 152 | 4 | 17301, 17318, 17335 | Never |
| 01111 | 64 | 0 | Never | 17301, 17318, 17335 |

```sh
python -m research.general.lamp_stop.loom 01011
python -m research.general.lamp_stop.loom 01111
python -m research.general.lamp_stop.loom 001 --depth 1
python -m unittest discover -s tests/python/general -p test_lamp_stop_loom.py
```

The replay builds the exact sampled cone, uses the packed runner when
available and independently checks the result against a literal
cyclic-tag interpreter. The Lean proof covers every future tick.
