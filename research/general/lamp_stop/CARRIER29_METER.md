# Transferring a running count into physical digits

The [715-site input fields](CARRIER29_COUNTER.md) leave a period-29 clock at their final port until a travelling pulse arrives. Their total number of ones determines when the clock first breaks. While they execute, that same clock drives a register immediately west of the port. At the break, its cells encode the count. One generated digit can change an independently initialized target on the very next Rule 30 step.

The port moves one physical site east per tick. The result concerns a local update on that moving register. An observer still has to locate the departure to interpret it.

## An upstream carry changes a downstream write

```sh
python -m research.general.lamp_stop.carrier29_meter 1011 2 --raise-at 1
```

The argument 2 selects the four-unit digit, with digits numbered from zero. The initial target can be set independently with `--payload 1`. The first line below is the normal orbit. The intervention in the second line changes just one cell generated from the second field, 156 ticks after that field becomes active. All remaining fields run under the same Rule 30 evolution.

| Run | First pulse | Three taps, low first | Decoded count mod 8 | Target, control, neighbor | Next target |
|---|---:|---|---:|---|---:|
| Ordinary 1011 | 9365 | 100 | 3 | 000 | 0 |
| Raise the generated zero | 9394 | 001 | 4 | 010 | 1 |
| Ordinary 1111 | 9394 | 001 | 4 | 010 | 1 |

For either payload and any input with count 3 modulo 8, the target at arrival equals the initial payload. It holds through the next tick. Raising **any** generated zero moves the contact 29 ticks later, again with the original target intact. Now the target flips. The same transfer to count 4 modulo 8 occurs without edits by using an extra one at initialization. The comparison with one edit checks which original cell mattered.

## How the register works

Let `i` be the requested highest digit and `N` the number of literal input fields. Append only zero fields to reach `L = 19 + 29r`, choosing the smallest permitted `r` for which `40 + 61r` is divisible by `2^i`. This depends only on `N` and `i`. It guarantees `N ≤ L < N + 29·2^i`. The port is at ray `n = 2 + 715L`. At tick `t`, ray `j` occupies physical site `t − j`.

Start a reference register with a single one and run it with the local clock. Tap `i` is the first ray where the reference differs from its start after `29·2^i` ticks. This definition uses only the level. The first nine offsets are 3, 8, 9, 12, 15, 16, 18, 22 and 24. In increasing ray order, copy the two-tick reference `10011` followed by zeros, starting at ray `n`. Set the ray just after the highest tap to the chosen payload. The two outer tails are blank to the west and period 35 to the east.

For H ones the pulse arrives at `T = 6 + 488L + 29H`. The padding implies

```text
T + 2 = 29 · (H + 8 · (40 + 61r)).
```

Unitriangularity in the moving frame means that a change at a ray cannot affect lower rays, and that the bit difference on the changed ray survives. Earlier taps therefore repeat after enough clock periods for the extra term to leave the selected taps and payload unchanged relative to a run of H periods. This gives three distinct results.

* The raw taps encode `H mod 2^(i+1)`. The external decoder recovers one digit at a time using the lower digits already read. Raw taps need not spell the ordinary binary expansion. Adding `2^j` to the count flips tap `j`, leaving the whole earlier register prefix unchanged.
* If `H = 2^i · k`, the top tap itself is `k mod 2` and its eastern neighbor is zero. The next Rule 30 tick XORs that top bit into the target. Flipping only the tap before this tick reverses the write. This is an ordinary local update and requires no decoder.
* The target remains independently writable throughout the history. Its value at the pulse may differ from its initial payload by a count-dependent bit. The four-unit carry above is an exact case where both histories restore the original payload at the contact.

The width and time are `O(N + 2^i)`, linear in the digit's weight and exponential in its index. Taking enough taps for an exact count of N inputs costs linear width and latency. These bounds concern a count of input fields. They do not give arbitrary independent binary storage at the cost of one field per binary digit. The changing interval before the break drives the register. The proofs do not show the pulse physically freezes that register or initiates another full pass.

## Checked in Lean

* [Clock and growing taps](../../../Rule30/LampStopCarrier29Meter.lean), [padding](../../../Rule30/LampStopCarrier29MeterPad.lean), [literal construction](../../../Rule30/LampStopCarrier29MeterBoard.lean)
* [Same-orbit encoding and external decoding](../../../Rule30/LampStopCarrier29MeterContact.lean), [raw gate and local intervention](../../../Rule30/LampStopCarrier29MeterWrite.lean)
* [Upstream edit](../../../Rule30/LampStopCarrier29MeterEdit.lean), [target transport](../../../Rule30/LampStopCarrier29MeterPayload.lean), [all 3-to-4 carries modulo eight](../../../Rule30/LampStopCarrier29MeterCarry.lean)
* [Replay](carrier29_meter.py) and [tests](../../../tests/python/general/test_lamp_stop_carrier29_meter.py) inspect the physical orbit with the accelerated sampler. The replay locates the marker among all possible departure ticks for that input length. The Lean proof covers every preceding tick.
