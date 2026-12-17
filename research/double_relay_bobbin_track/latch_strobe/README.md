# Detecting a halt from incomplete read timestamps

The [eight-rule latch](../latch/README.md) can be monitored
using **one stored timestamp**. Observe the dates when the external
Queue reader samples Rule 30. An arbitrary infinite subsequence suffices.
The listener gets no head bits, coordinates, phase, command numbers or
notification of a missed date.

[Strobe.Guard.detects](../../../Rule30/DoubleRelayBobbinTrackLatchStrobeGuardRun.lean)
proves that each report implies a halt of the simulated computation.
After a halt the listener reports in every sufficiently late group of
twenty retained intervals. The bound counts **received** intervals,
regardless of how many genuine observations were lost in between.
The listener may start at any genuine read and use an arbitrary time
origin and common power-of-two change of units.

The timestamp is an unbounded integer. The external moving reader still
updates its own scheduling counters from actual cell values and the
program. The result assumes exact timestamps on that schedule and no
injected observations. A stationary Rule 30 alarm remains open.

## The two-date test

Let D be the positive difference between the incoming date and the saved
date. Remove all factors of two to obtain the odd part q. Set c to 2 when
q mod 64 is 35, 43 or 59, and to 8 otherwise. Compute

```text
R = (−c q − 4) mod 2^63
```

Read the lowest twenty octal digits of R in order from the least
significant. A 4 encodes a low, a 6 a high. Only final padding digits may
be zero. If any other pattern occurs the parse fails. Report precisely
when the parse succeeds with fewer than twenty letters and one high.

[Strobe.exact_hit](../../../Rule30/DoubleRelayBobbinTrackLatchStrobeRecover.lean)
gives the complete criterion for **any** pair of read dates. The earlier
raw tape must have fewer than twenty bits with exactly one high. In
addition, the two dates must span at least twenty source commands, or
exactly nineteen commands with a low at the later head. This exception
comes from the extra sampling delay on the [launch clock](../latch_cache/README.md).

The reason the detector works is that a sample interval starting at
command k and ending at t, with t−k ≥ 3, satisfies

```text
c q + B(earlier tape) + 4 = 8^(t−k) (B(later tape) + 4).
```

Here B is the octal encoding above. For a long enough interval the low
digits recover the earlier tape. The factor c depends on the earlier
head. [Strobe.gap and Strobe.head](../../../Rule30/DoubleRelayBobbinTrackLatchStrobe.lean)
justify the normalization and the six-bit classifier.
[Short intervals](../../../Rule30/DoubleRelayBobbinTrackLatchStrobeShort.lean)
need a separate proof, since the later tape can affect the low digits.
[Width](../../../Rule30/DoubleRelayBobbinTrackLatchWidth.lean) proves that a
nonhalting run always has at least two pending highs. Once the latch
settles, every tape has exactly one high and length at most nineteen.

## When to replace the saved timestamp

Save the first timestamp. On each later sample, replace it if the
listener reports. Also replace it if the twenty-digit parse succeeds
and octal digit 21 of R is different from 2. Otherwise keep the old
timestamp.

The [simpler 60-bit version](../../../Rule30/DoubleRelayBobbinTrackLatchStrobeWindows.lean)
replaces its timestamp on every successful parse. At distance nineteen,
a later high can produce a full twenty-letter parse, causing a silent
replacement. Two consecutive silent replacements in the repeating
regime would demand two highs nineteen commands apart. All high offsets
are even, so the simpler version reports within 39 retained intervals.

The [extra digit](../../../Rule30/DoubleRelayBobbinTrackLatchStrobeGuard.lean)
avoids this delay. In a terminal tape beginning with a high, the next
position is low, so B mod 64 is 38. At distance nineteen this contributes
−42 mod 64, or octal 26, just above the earlier tape. The extra digit is
therefore 2 and the listener keeps the earlier date. Any gap of 21 or
more commands always allows replacement, even before the computation
halts. This lets the listener advance through arbitrarily long live runs.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchStrobeWindows Rule30.DoubleRelayBobbinTrackLatchStrobeGuardRun
python3 -m research double_relay_bobbin_track_latch_guard
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch*.py'
```

The replay derives the external clock dates from literal tag commands.
Begin one command into the repeating orbit and retain every date.
The baseline reports at retained indices 38, 57, 76 and 95. With the
extra digit the same data give reports at 20, 40, 60 and 80.

For the [two inputs](../latch_reader/README.md) using
payload `010`, keep just source indices
`0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049`.
The listener sees only the resulting dates. It reports at retained
indices 8, 10, 11 and 12 on `00000`, and stays silent on `00100`.
