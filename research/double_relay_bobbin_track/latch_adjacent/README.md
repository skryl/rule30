# Recovering missing command counts from noisy strobe dates

Take any infinite subsequence of genuine read dates, in order. The
[adjacent listener](../../../Rule30/DoubleRelayBobbinTrackLatchJitterListener.lean)
receives one integer per retained date. Its mode is fixed at startup.
It uses one unbounded register and at most 69 additional bits of memory.

* Each pair of consecutive received dates recovers their exact
  duration and the earlier raw head bit. The same pair tells whether
  any genuine read dates were missed.
* A third retained date gives the **exact number of commands** in the
  first interval. Subtract one for the number of missing observations.
* For the [literal input](../../../Rule30/TrackOriginClock.lean) of the fixed
  eight-rule interpreter, an alarm occurs exactly for halting
  computations. In the halting case every sufficiently late window
  of twenty retained intervals contains an alarm.

The claims allow independent absolute timing errors. The observation
schedule comes from the external moving reader. There is no claim of a
stationary Rule 30 alarm or tolerance of injected dates.

## A four-bit test

Let D be a positive difference of actual strobe dates. Strip the powers
of two to obtain its odd part u. Extract just

```text
n = floor(u / 8) mod 16.
```

The earlier head is high exactly when `n = 1` or `n mod 8 ≥ 4`.
The gap spans a single command exactly when `n < 2`.
[Adjacent.identifies](../../../Rule30/DoubleRelayBobbinTrackLatchJitterNibble.lean)
proves both criteria even if the intervening words grow without bound.
At distance one the high and low give 1 and 0 respectively. At
distance two the first two pending bits suffice to calculate the
four-bit test. For longer intervals, write B for the octal body
encoding and c for 2 on a high opening head or 8 on a low. The
[strobe identity](../../../Rule30/DoubleRelayBobbinTrackLatchStrobe.lean) gives

```text
c u + B(earlier) + 4 = 8^distance (B(later) + 4).
```

The right side is divisible by 1024. The first three letters of the
earlier word therefore determine enough of u to separate the two
heads. Every genuine opening in this latch has at least five letters.

## Adaptive precision and command counts

Use R for the binary logarithm of the Queue panel period and e for a
common rescaling of time by `2^e`. Add the raw input length plus one
to e for the literal clock. The time origin can be chosen arbitrarily,
and the retained command numbers r(i) are hidden from the listener.

| Received date i | Launch error bound | Strobe error bound |
| --- | --- | --- |
| 0 and 1 | 2^281 | 2^282 |
| i ≥ 2 | 2^(R + e + 3 r(i−2)) | 2^(R + e + 3 r(i−2) + 1) |

The listener [rounds](../latch_jitter/README.md)
every incoming interval to the nearest multiple of eight times its
current precision. Both dates are subject to error. On a recovered
strobe duration with opening command k, the number of trailing zero
bits equals `R + e + 3k` plus one for a high head or three for a low
head. Subtract two for a low head. The result is the new precision
exponent `R + e + 3k + 1`. On the launch clock use the trailing zero
count directly. Each newly learned exponent is at least three larger
than the preceding one. Their difference divided by three therefore
reveals the command spacing.

[Adjacent.recovered and Adjacent.count](../../../Rule30/DoubleRelayBobbinTrackLatchJitterAdjacent.lean)
prove these formulas. [Adjacent.exact](../../../Rule30/DoubleRelayBobbinTrackLatchJitterAdjacentRun.lean)
recovers all retained dates up to a common offset.
[Adjacent.Origin](../../../Rule30/DoubleRelayBobbinTrackLatchJitterAdjacentOrigin.lean)
specializes them to the literal interpreter clock.

## Bounded memory for combining intervals

The [exact strobe listener](../latch_strobe/README.md)
may need several retained intervals to identify a report. Their sum
can be enormous. The new listener saves only the low 63 bits of its
odd part and a shift.

Write A for the valuation of the sum, L for the current learned
exponent. The next duration is divisible by `2^(L+3)`, and
`A ≤ L+2`. Adding it cannot change A. Consequently the odd part
updates by adding the new duration divided by `2^A`. Once
`L+2−A ≥ 65`, all further additions vanish modulo `2^63`.
The shift saturates at 65. The low bit of the odd part is always one,
so 62 other bits suffice. An empty marker and 66 possible shifts need
at most `1 + 66 × 2^62` states. [Carry.injective](../../../Rule30/DoubleRelayBobbinTrackLatchJitterCarry.lean)
packs these into 69 bits.

[Carry.equivalent](../../../Rule30/DoubleRelayBobbinTrackLatchJitterCarryRun.lean)
and [Listener.exact](../../../Rule30/DoubleRelayBobbinTrackLatchJitterListener.lean)
show that every report and refresh agrees with the exact ordinary
detector. The storage bound concerns persistent state. Arithmetic
still operates on unbounded integer inputs.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchJitterListener
python3 -m research double_relay_bobbin_track_latch_adjacent
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_adjacent.py'
```

Using the [same sparse dates](../latch_jitter/README.md)
and alternating signs of the larger maximum errors gives

| Initial word | Recovered opening heads | Report indices |
| --- | --- | --- |
| `00000` | `100100010000` | 8, 10, 11, 12 |
| `00100` | `100001000000` | none |

Both runs recover command spacings
`1, 8, 7, 42, 143, 4, 15, 1, 1, 34, 257`.
The final interval from command 513 to 2049 needs one more
observation to recover its spacing. Its opening bit and the fact that
it spans multiple commands are already available.
