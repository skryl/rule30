# A stationary receiver after a register program

The [divider and its 58-tick rail](CARRIER29_RIM.md) can listen to a running
[register program](CARRIER29_REARM.md). In one use, a live zero test chooses
which of two fresh input words to count. On that same orbit a fixed detector
reports whether the selected word contains a one. The program can be
arbitrarily long. The position of the detector and the pattern it recognizes
stay fixed.

## How to recognize the output

Look for the following two conditions in a single row.

* Sites −307 through −294 read `10111011011011` in increasing site order.
* At least one of sites 0 and 1 is high.

At the first matching row read the answer at site zero. The clock, answer
and program length are unnecessary for recognizing this row.
[Site](../../../Rule30/LampStopCarrier29RimSite.lean) proves this for a
counter entering at tick `T` with value `70k+b`, where `b` is one bit.
The output is `b XOR (k mod 2)`. Each unit of `k` delays the first match
by 8,497 ticks. The fixed part of the arrival date depends only on `T`.

The key difficulty is false positives before the receiver is ready. Knowing
the correct receiver layout at a late time does not usually specify the
earlier configuration. For this stock a local `010` forces an inverse.
[Back](../../../Rule30/LampStopCarrier29RimBack.lean) and
[Guard](../../../Rule30/LampStopCarrier29RimGuard.lean) bound the part of
the stock that can differ from the reference when tracing backwards.
Each 85 ticks costs at most three 293-site plates. The installation reserves
that many plates and up to 140 extra for alignment. The first-match theorem
covers every tick from time zero, including all earlier instructions.

## Two ways to send a choice

[Signed](../../../Rule30/LampStopCarrier29RimSigned.lean) first gives an
output for any register program. A final zero or positive test produces a
bit, the case `k=0`. Its second construction uses a live positive test to
choose a word. The bank of paired commands is repeated 35 times and each
selected one contributes two units of the register count. A final constant
bit gives a register of the form `70k+b`, with `k` the selected tally. Both
arrival time and the physical bit at site zero then depend on the tally.

[Choice](../../../Rule30/LampStopCarrier29RimChoice.lean) also gives a
shorter construction. Use one copy of the paired words, then apply a final
positive test to the selected tally. An optional intervention flips just the
generated decision cell 68 ticks into the bank instruction. This selects
the other word, with the same input, sensing rule and output date. The
ordinary simulation makes no changes after initialization.

In either construction a first match occurs even for a false answer. These
are data receivers. There is no proof here of permanent silence on a
nonhalting computation. For a repeated physical decision with a fresh count
at its output, see [Return](CARRIER29_RIM_RETURN.md).

## Replay

With `orbit_fast` built, run

```sh
python -m research.general.lamp_stop.carrier29_rim_choice 1 --banks 0,1
python -m research.general.lamp_stop.carrier29_rim_choice 1 --banks 0,1 --edit
python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_choice
```

Both runs first match at tick 277,469. The natural decision chooses the
first bank, so the payload is zero. With the single-cell edit the payload
is one. The replay uses the shorter construction, observing the two
fixed windows at every tick from startup.
