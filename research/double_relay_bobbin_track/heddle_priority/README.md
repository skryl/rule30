# Four independent digits reach one stationary input

Four independently writable cells control when [Heddle](../heddle_settle/README.md)
first switches on. The first zero wins. As long as all earlier digits
are high, each successive digit appears at site 8. Replacing that
one newly generated cell by either u makes the next register result
NOT u, whatever the original digit or later digits. The ordinary orbit
uses no interventions.

## One board, sixteen inputs

Keep the Heddle western stock. Set sites 0 through 37 to `0x219f70997a`,
least significant bit first. Through site 2807 the remainder is blank
except for the four inputs below. The continuation from 2808 is arbitrary.

| Initial site | Return n | Read site 8 at tick 11n | First high at site 2 if this zero wins |
| --- | ---: | ---: | ---: |
| 300 | 77 | 847 | 858 |
| 429 | 125 | 1375 | 1386 |
| 565 | 191 | 2101 | 2112 |
| 744 | 231 | 2541 | 2552 |

For each live row in the table, site 2 is low, site 4 is high and the
eight cells at sites 2 through 9 contain `0x5e` for a one or `0x9e` for
a zero. All four higher cells needed by the next calculation are free.
The proof of the intervention permits every combination of these four
cells.

All sampled register values before the winning high are zero. After
that high they stay high. On input `1111` the register stays low at every
return, entering the [low invariant](../heddle_hold/README.md)
at tick 2772. For example, `1100` and `1101` both first reach high at
2112. No assertion about the value of the fourth received digit is
needed after either of those decisions.

## Read from an unknown phase

Slide an eight-sample window by one tick at a time on site 2. These are
the only accepted words. Samples are shown in increasing time order.

| Window | Meaning |
| --- | --- |
| `01001111` | Low now, low at the next return |
| `01000100` | Low now, high at the next return |
| `11111111` | High now, high at the next return |

Every return gives exactly one accepted window starting two ticks
later, including return zero. The proof excludes all other start ticks
even across arbitrary concatenations of the three block types.
The unique rising window starts at 849, 1377, 2103 or 2543 according to
the earliest zero. The all-ones input never shows that window.

The result covers this fixed four-input installation. It supplies a
single irreversible decision. While still waiting, later data reach the
same physical input. An indefinitely extensible input train and a way
to continue admitting independent data after the first zero remain open.

## Verification

The namespace is `Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority`.

* [read, common and early](../../../Rule30/DoubleRelayBobbinTrackHeddlePriority.lean)
  prove independent settings and shared startup.
* [received, contact and forever](../../../Rule30/DoubleRelayBobbinTrackHeddlePriorityRead.lean)
  certify the eight-cell packets and the quiet branch.
* [test, output and partialTrace](../../../Rule30/DoubleRelayBobbinTrackHeddlePriorityResult.lean)
  identify the winning digit and entire stationary trace.
* [control, use and edit](../../../Rule30/DoubleRelayBobbinTrackHeddlePriorityUse.lean)
  prove the one-site causal intervention.
* [detect, heard_iff, rise and repeated](../../../Rule30/DoubleRelayBobbinTrackHeddlePriorityAlarm.lean)
  classify every eight-tick window.

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddlePriorityAlarm
python3 -m research double_relay_bobbin_track_heddle_priority --all
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_heddle_priority.py -v
```
