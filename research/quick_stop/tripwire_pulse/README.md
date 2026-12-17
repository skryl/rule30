# A stop packet that needs no clock phase

[Watch the arrival](https://rule30.computer/#circuits?demo=growth&mode=tripwire&t=904) · [Compare the other route](https://rule30.computer/#circuits?demo=growth&mode=tripwire&word=101&t=904)

Read sites 28, 29, 30 and 31 from left to right. **A single row
containing 0101 there can stop the [Tripwire queue](../tripwire/README.md)
at any phase of its 22-tick loop.** The packet may arrive between
commands. Site 3 reports with its usual vertical word 11101.

The proof rules out 0101 during continued waiting, checks that
imposing this word on one row is enough to cause a proper stop,
and identifies a natural occurrence in the moving-source orbit.
An indefinitely waiting Tripwire row and a moving sender that
transmits on an arbitrary cyclic-tag halt remain open.

## An opening on every tick

Consider a lap starting at tick 22j. Suppose the undisturbed queue
would write 11 on this lap and on the following two laps. This is
a hypothesis about the original orbit, verified independently for
the long example. The sender never has to test this hypothesis or
inspect the command number.

Pick any of the 22 ordinary ticks of this lap. The four sites cannot
already contain 0101. If that word is supplied on this tick, leaving
everything through site 27 unchanged, the stop is guaranteed.
The entire row east of site 31 may be replaced at arrival. Rule 30
then runs by itself. No further input is required.

The current write of 11 and its reread both survive. The next write
selects 0 or 10, possibly after one more ordinary write of 11.
The last symbols are read out before the queue becomes empty. Site 3
keeps its eleven-tick rhythm until an extra high completes 11101.
The word occurs exactly once.

| First changed write | Appended word | First empty | Alarm |
|---|---|---|---|
| +22 | 0 | +44 | +65 |
| +22 | 10 | +55 | +76 |
| +44 | 0 | +66 | +87 |
| +44 | 10 | +77 | +98 |

Offsets are from the **start of the lap** containing the arrival.
The alarm is always 21 ticks after the first empty tape. Measured
from the arrival tick itself, a uniform bound is 44 through 98 ticks.

## The unedited moving source

In the [moving-source example](../tripwire/README.md), the
computation writes 100 on tick 154. Site 63 goes high on tick 704.
Sites 26 and 27 exchange values on tick 902 relative to an ordinary
waiting lap. Two ticks later, **0101 appears for the first time**
at sites 28 through 31. The queue writes 10 at 924, empties at 957
and site 3 reports at 978.

For each of the eight possible assignments of the generated cells
on a fresh copy, the four-site word occurs at tick 904 exactly when
the data are 100. If the later relay is also set explicitly, its
value alone decides whether the word appears on this tick.

The natural appearance is an observation during a stop sequence
already under way. Sufficiency of an arrival during a continuing
loop is a separate causal test. The natural example does not show
that this particular four-cell occurrence caused the whole release.
The packet can appear more than once, and some stops have no packet
before their alarm. The unique alarm remains the site-3 word.

On **every** Tripwire board, seeing 0101 implies that an alarm has
occurred already or will occur within 98 ticks. In particular a
permanently waiting board cannot show it. This implication has no
timing hypothesis.

## Testing every arrival tick

The [long witness](../tripwire_window/README.md) reports on tick
7644 when left alone. The proof covers 7,546 consecutive alternative
arrival ticks, 0 through 7545 inclusive. Each comparison starts from
the same initial row. It sets just sites 28 through 31 on one tick
and lets Rule 30 continue. Every comparison gives an earlier alarm.
In raw replay, the four offsets in the table occur on 1,715, 2,058,
690 and 3,083 copies respectively.

[Access](../../../Rule30/QuickStopTripwirePulseAccess.lean) checks both
possibilities for the first unprotected cell at each step. It
separates the phases still able to return to the waiting prefix
from the phases already unable to do so.
[Response](../../../Rule30/QuickStopTripwirePulseResponse.lean) proves the
asynchronous release. [Result](../../../Rule30/QuickStopTripwirePulseResult.lean)
gives the all-time implication and every comparison tick.
[Natural](../../../Rule30/QuickStopTripwirePulseNatural.lean) verifies the
unedited arrival and the data and relay controls.

```sh
python -m research quick_stop_tripwire_pulse --all
python -m research quick_stop_tripwire_pulse --lean | diff - Rule30/QuickStopTripwirePulseTable.lean
python -m unittest discover -s tests -p 'test_quick_stop_tripwire_pulse.py'
lake build Rule30.QuickStopTripwirePulseNatural
```
