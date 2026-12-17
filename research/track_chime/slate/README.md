# Four cells on one row replace a moving reference

Every comparison in the [Snap](../snap/README.md) circuit can
now use **four bits of the current Rule 30 row**. There is no
stored copy of a reference voltage and no permanent mark on a ray.
The rule works for every finite tag table and input, at every live
contact, with no bound on elapsed time.

This is a reduction of the **auxiliary observer**. Many unrelated
cells pass the same four-bit test. The observer still supplies the
launch dividers, remembers which flags and pulses are live, updates
a growing row of small memories and sends the alarm back. Its fixed
alarm at zero is an additional bit. A binary Rule 30 halt signal
remains open.

## The four-bit test

On the current row at an active site x read a, b, c, d at
x, x+3, x+4, x+5, respectively. End this flag when

```
a XOR (d AND (b == c))
```

is true. No earlier rows are needed. To see the mechanism, look at
the protected Flare half of the [original board](../cone/README.md).
At x = −5 every phase of that oscillator, with every possible
allowed state of its eastern shield, satisfies
`a == (d AND (b == c))`. When an active flag meets the first
differing ray, the three eastern readings still agree with this
background and the first reading is complemented. The same test
therefore detects the change immediately.

## From a raw expiry to a queue operation

Let D be the start of the blank eastern tail. The two startup chains
produce flag launches and data pulses. Both use D+7 initial binary
dividers. The data chain also skips its first pulse and applies one
octal filter per input bit. The flag alone starts with label zero.

A flag of index n begins in column n−5 at tick n+2. If it lives,
it stays in that column. It examines a new eastbound moving ray at
each tick. Each ray stores a counter modulo 8^L for maximum appendant
length L, plus one of **three** slot values.

| Previous active contact | Stored value | At the next active contact |
| --- | --- | --- |
| Passed the test without expiring | Empty | No increment or pulse |
| Expired without selecting a pulse | Increment | Advance the passing flag label |
| Expired with a selected pulse | Increment and release | Advance the passing flag label and emit the pulse |

The slot updates only on active flags. At a true register ray, the
expiring and passing flags alternate. Therefore the last active
contact already tells every passing flag whether to count this
ray. Keep the count modulo three times the number of rules. The
[one-slot writer](../snap/README.md) reads the command and phase
on expiry. Only an incoming data pulse coincident with an empty
command sends the auxiliary alarm.

At every writer the resulting pulses and alarms agree exactly with
Snap, after translating the location and tick. The auxiliary signal
arrives at zero 2D+10 ticks earlier. It still recurs after any finite
cutoff if and only if the [fixed five-phase interpreter](../../penta/overview/README.md)
halts on the encoded two-counter program and starting configuration.

## Lean checks

* [Face](../../../Rule30/TrackChimeSlateFace.lean) verifies the four-site
  identity on the complete shield invariant and the reversal at
  a changed ray. [Scan](../../../Rule30/TrackChimeSlateScan.lean) proves
  equivalence to the old comparison on active flags.
* [Rank](../../../Rule30/TrackChimeSlateRank.lean) and
  [Tone](../../../Rule30/TrackChimeSlateTone.lean) prove that one delayed
  increment gives the exact label on each expiry.
* [Writer](../../../Rule30/TrackChimeSlateWriter.lean) proves complete pulse
  and alarm equivalence, including arbitrary later traffic after
  a real empty. [Cell](../../../Rule30/TrackChimeSlateCell.lean) gives the
  finite transition `Slate.advance` and proves `Slate.state` on
  every ray and tick.
* [Result](../../../Rule30/TrackChimeSlateResult.lean) gives `Slate.physical`,
  the necessary four-bit condition on each emitted alarm,
  `Slate.observed`, the exact time translation, and `Slate.universal`
  and `Slate.skipped`, the auxiliary halt equivalences.
* [Loader](../../../Rule30/TrackChimeSlateLoader.lean) gives the two finite
  startup chains, their spacetime coordinates and the output
  message at every launch. Their tick-zero part lies within −5 to D.

## Exact replay

```sh
python -m research track_chime_slate --count 3
python -m unittest discover -s tests -p test_track_chime_slate.py
```

The [SIMD runner](../../../native/track_chime_slate.cpp) advances every binary tick
in a 128-ray band. In the four one-rule fixtures the first 21
dividers are batched into one bounded counter. The sparse auxiliary
steps run only on launches and their descendants. A diagnostic
monitor prints the first contacts and retries. No list of locations
or visits drives the computation.

| Initial | Appendant | Observed heads | Four raw bits per contact | First auxiliary return due |
| --- | --- | --- | --- | ---: |
| 1 | 0 | 1, 0, empty | 1000, 1011, 1110 | 268,435,500 |
| 1 | 1 | 1, 1, 1 | 1011, 1011, 0001 | |
| 0 | 0 | 0, empty, empty | 1011, 1010, 1010 | 33,554,463 |
| 0 | 1 | 0, empty, empty | 0001, 1010, 1010 | 33,554,475 |

The [wrapper](track_chime_slate.py) checks the observed raw bits and
labels and calculates the auxiliary return dates at unit speed.
Notice that 1011 occurs at both high and low commands. The raw
test supplies the end of a flag. The label gives its meaning.
