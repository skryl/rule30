# Recovering a complete tape from a clock

One **absolute** [literal strobe date](../../../Rule30/TrackOriginClock.lean)
determines the entire pending raw tape. With an unknown time origin,
two sufficiently separated dates determine **both tapes and the exact
number of commands between them**. A successful reading certifies the
end of the tape. The decoder takes no table, input, length, phase or
command number.

[Physical.window](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapePhysical.lean)
connects these records to physical values. If command k has pending
tape u, then for every i below its length, the Rule 30 cell at the
literal reader's site and date for command k+i equals u[i]. Thus
recovering the tape also recovers an entire block of genuine read
bits, including ones whose dates were omitted.

The input dates come from the external moving Walker. Its scheduling
work and use of raw Rule 30 samples remain essential. The tape
decoder performs unbounded integer arithmetic. These results do not
supply a stationary alarm inside Rule 30.

## One absolute reading

Write B(u) in octal, with the first tape symbol in the least
significant position, digit 4 for low and 6 for high. Let R be the
binary logarithm of the panel period and W the initial raw tape length.
The initial age in the literal construction cancels the subtraction
in the strobe clock. For the tape at command k the result is

```text
date = 1 + 2^(W + 1 + R + 3k) (B(u) + 4).
```

Subtract 1 and remove all powers of two to obtain an odd integer q.
If q mod 64 is 21 or 29, then B(u) = 2q − 4. Otherwise B(u) = 8q − 4.
Parse the resulting octal digits until the number is zero.

[Single.parameters and Single.shifted](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapeSingle.lean)
prove this with an arbitrary unknown nonnegative exponent and any tape
of length at least three. The latch always has at least five letters.
[Single.script](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapeSingle.lean)
applies it to every command of the fixed two-counter interpreter.
No bound on the command number or tape length is supplied in advance.

## Unknown time origin

Take a positive strobe interval D and let q be its odd part. Use the
[four-bit test](../latch_adjacent/README.md) on D to
choose c equal to 2 for a high opening head or 8 for a low. Set
x = cq + 4. For a launch interval set x = q + 1 instead. With u and v
the earlier and later tapes and z the command distance, the clock
identity gives

```text
x + B(u) = 8^z (B(v) + b),      b = 4 for strobes, 1 for launches.
```

Read the opening tape by iterating these rules on x.

| Condition | Action |
| --- | --- |
| x mod 64 = 0 | Accept the complete record |
| x mod 8 = 4 | Emit low and replace x by (x+4)/8 |
| x mod 8 = 2 | Emit high and replace x by (x+6)/8 |
| Otherwise | Wait for a later observation |

The first rule asks for two consecutive vacant octal positions
above the recovered letters. A shorter record cannot masquerade as
a full tape. If any of the opening tape remains, its unconsumed
suffix begins the later tape. This constrains the carry in the
two vacant positions. At exact exhaustion a separate octal argument
rules out a spurious record. [Pair.unique](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapePair.lean)
checks both cases.

[Pair.exact](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapePairRun.lean)
gives the sharp condition. The test succeeds at distance at least
length(u)+2. It also succeeds at distance length(u)+1 for a strobe
interval ending on a low. No other pairs succeed.

Once u is known, compute A = x + B(u) using the original x. Let ν
count the trailing binary zeros. The strobe distance is
`floor((ν(A)−1)/3)`, because ν(B(v)+4) is either 1 or 3 for a
nonempty tape. Launch distance is `floor(ν(A)/3)`. Dividing A by
`8^z` and subtracting b now yields B(v) exactly.
[Tape.follow](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapeRun.lean)
works for every later retained reading, including the immediately next
command. The same module also offers a delayed decoder using the
known number of commands once a third observation arrives.

## Independent errors, calibration and restart

The [literal pair theorem](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapePhysical.lean)
allows independent errors up to `2^282` on both readings. It also
covers a common additive shift a and a common scaling by `2^e`,
with error up to `2^d` whenever `d+2 ≤ W+1+R+3k+e`.
The observer quantizes the noisy opening date to units of `2^d`
and rounds the difference to the nearest multiple of `2^(d+3)`.

A successful noisy pair estimates the effective epoch `a+2^e`.
The corrected valuation of the interval gives the opening exponent.
Subtract the corresponding signal from the noisy opening date,
clamping at zero. The estimate is within the original error bound.
[Calibration.independent](../../../Rule30/DoubleRelayBobbinTrackLatchJitterTapeOrigin.lean)
proves that subsequent single-date reads require only that estimate.
The unknown binary exponent may change independently for each
reading, even with another input, if the effective epoch and error
conditions are preserved.

With the [adaptive receiver](../latch_adjacent/README.md)
the error bounds can grow instead. Sum the recovered adjacent
durations from any selected opening until the pair test succeeds.
At most length(u)+2 future retained dates are needed. The Python
`TapeReader.restart()` restarts this search at the current observation
while preserving learned timing precision. Restarting the clock itself
also works at any genuine command, with the original startup error
bounds on its first two new readings.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchJitterTapeOrigin
python3 -m research double_relay_bobbin_track_latch_tape
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_tape.py'
```

The Python example computes external event dates from literal tag
commands. For payload `010` and input `00000`, keep commands
201, 204, 222, 287 and 2049. Apply a common shift and binary scale,
then alternate errors of ±2^282. The first interval is too short.
Commands 201 and 222 yield complete tapes `0000000001000000000`
and `000000000000100000` and spacing 21. The next two spacings are
65 and 1762. The calibrated single-date read at 2049 gives
`01000000000`. Tests compare recovered records with independently
stepped queues, future raw heads and the exact pair threshold.
