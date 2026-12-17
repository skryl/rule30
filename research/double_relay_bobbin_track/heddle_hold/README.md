# An unguarded eastern bit starts a permanent stationary alarm

Place the [Heddle](../heddle/README.md) receiver at its
usual site. The western stock is unchanged. Set sites 2 through 33 to the
32 low-first bits of `0x198d8a2ce >> 2`. Site 34 is the input. Sites 35
and up are completely arbitrary, including different continuations for
the two cases. Run ordinary Rule 30 without edits.

**Watch only site 2.** On a high input the word `0101` begins at ticks
65, 76, 87 and so on forever. On a low input it never occurs. Even after
missing an arbitrary number of reports the same detector still works.
The observer can begin at any tick and slide by one. No phase information
or startup exception is needed. All eight possible three-sample words
occur before tick 16 in both cases, so four samples are necessary for a
nontrivial predicate of consecutive samples that never accepts on low.

An earlier transient signal is `01000`. It begins exactly at ticks 57 and
61 for high and never for low. Its first occurrence ends at tick 61, when
the two column traces first differ. The registered answers every eleven
ticks from tick 66 onward equal the original site 34 on both branches.

## Complete site-2 history

Use the following eleven-sample blocks in increasing time order.

| Block | Samples |
| --- | --- |
| H | `10111111110` |
| L | `00010011110` |
| F | `00010001000` |

A low input gives H and then L forever. A high input gives H, four L
blocks, F and then H forever. The longer recurring word `01011` occurs
at exactly the same dates as `0101`. A four-bit detector for `1011`
alone would fire on the common initial block.

Each tick in the finite approach proof stores a set of possible words
at sites 0 through w−1. For each member it verifies the actual sample
and both possible bits at site w, projecting the next word to a possibly
smaller width. The low route reaches an invariant on 36 sites at tick 33
using 297 words over 34 ticks. On the high route the width shrinks from
35 to 5. Its 119 words cover 78 ticks through tick 77. At that point
sites 2 through 4 are all high. This suffices for perpetual H independent
of the entire remaining row.

The two invariant proofs close 313 and 113 words respectively across
the eleven phases, with a fresh arbitrary bit allowed at every step.
Only the samples are proved periodic. The whole orbit need not repeat.

## An independently writable register and a limitation

A different loading gives L or H immediately. Set sites 0 through 35
to the little-endian word `0xbef0997a + 4*b`, leaving the prescribed
Heddle west and its sites 0 and 1 intact. Only site 2 changes with b.
Starting low, externally setting site 2 to one at any tick 11n starts
permanent H. The word `1011` in the entire history then starts exactly
at 11n, 11(n+1), and all subsequent returns. This experiment tests a
single-site edit. The site-34 construction above takes no such action.

Some preparation matters. For an unrestricted register immediately
after a one, compare the two continuations beginning at the register
`10000…` and `01111…`. They agree everywhere after one tick. Even
using a common continuation for the two inputs, any prescribed eight
guard bits at sites 3 through 10 can be followed by 126 zeros at 11
through 136. Then by tick 132 both choices of site 2 settle into H.
No constraint on sites 137 and above is needed.

This gives a persistent physical readout of one incoming bit. A mechanism
for waiting through arbitrarily many unscheduled low commands before the
first high still needs a separate construction.

## Verification

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Heddle`.

* [Hold.Safe.trace and Hold.high](../../../Rule30/DoubleRelayBobbinTrackHeddleHold.lean)
  prove the two permanent modes. [Hold.loaded and Hold.Safe.train](../../../Rule30/DoubleRelayBobbinTrackHeddleHoldAlarm.lean)
  give the single-cell and late-edit cases.
* [Hold.merge, Hold.lost and Hold.common](../../../Rule30/DoubleRelayBobbinTrackHeddleHoldLimit.lean)
  give both obstructions.
* [Switch.path](../../../Rule30/DoubleRelayBobbinTrackHeddleSwitchPath.lean)
  checks a general shrinking sequence. [Switch.checked](../../../Rule30/DoubleRelayBobbinTrackHeddleSwitchData.lean)
  supplies the two routes.
* [Switch.trace, Switch.delivered and Switch.recurring](../../../Rule30/DoubleRelayBobbinTrackHeddleSwitch.lean)
  cover all ticks. [Switch.first, Switch.early, Switch.short and Switch.minimal](../../../Rule30/DoubleRelayBobbinTrackHeddleSwitchShort.lean)
  give the first discrepancy, both detectors and the lower bound.

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddleSwitchShort Rule30.DoubleRelayBobbinTrackHeddleHoldLimit
python3 -m research double_relay_bobbin_track_heddle_hold --check
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_heddle_hold.py
```

The replay reconstructs every invariant and approach set, then compares
them with the Lean certificates. The tests also compare with scalar
light cones, cover late edits through 39 rounds and check all 512
assignments of sites 2 through 10 against a common continuation.
