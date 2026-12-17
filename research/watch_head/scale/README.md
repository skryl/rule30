# Comparing the full updated amounts in the four-register machine

Two arbitrary initial naturals U and V undergo a physical update
that adds one to U and preserves V. **A fixed three-site observer
at the origin then tests whether U+1 equals V.** Neither ordering,
input width nor a stopping time is supplied to the observer.

The [four-register machine](../rates/README.md) keeps running
throughout the comparison. Its local parity choice selects which
of A and B to increment. The newly written pair sends the signal
used by the full comparison. On the branch where the left packet
arrives first or ties, the full result also selects a further write.
The entire comparison returns at translated sites, with all four
amounts larger.

## Three runs with identical parity decisions

```sh
make orbit_fast
python3 -m research watch_head_scale 3 2
python3 -m research watch_head_scale 3 4
python3 -m research watch_head_scale 3 6
python3 -m research watch_head_scale 3 4 --flip x
python3 -m unittest discover -s tests -p test_watch_head_scale.py
```

| Observation | V=2 | V=4 | V=6 |
| --- | --- | --- | --- |
| U,V at tick 736 | 4,2 | 4,4 | 4,6 |
| A,B at tick 1,472 | 2,0 | 2,0 | 2,0 |
| Signal at tick 1,473 | 1 | 1 | 1 |
| First report tick | 5,590 | 7,638 | 7,638 |
| Sites −1, 0, 1 | 100 | 101 | 001 |
| Next center bit | 1 | 0 | 1 |
| Further record write | 00 | 11 | Outside writer condition |

In these examples the same local controller produces the same
signal. Only the middle run reports equality. The comparison refers
to U and V at tick 736. V already increases at tick 1,472, and
the machine continues to change both pairs.

The last command with `--flip x` is a diagnostic. Changing only
the newly written A parity at tick 1,472 on the middle run changes
the report from 101 to 100 and the write from 11 to 00. A change
only to the B parity has this effect too. The first three examples
use ordinary evolution with no interventions.

## Two decisions

For any U and V let Q be the initial parity of U. Choose A and B
arbitrarily with parity NOT Q. The optional arguments `--a` and
`--b` give their respective integer quotients on division by two.
The hand starts at zero.

1. At tick 736 the upper amounts are U+1 and V. The lower parities
   X and Y are 1 and 0.
2. Over the next 736 ticks the freshly written upper parity and the
   retained upper parity select A if they agree or B otherwise.
   Write C for their equality bit. The new X and Y are both NOT C.
3. At tick 1,473 a physical NOR sends C toward the origin. The
   two independent distances determine whether the full amounts
   match. Both upper and lower pairs continue to operate.

Let H and D be the distances to the two launch sites.

```text
H = 2,070 + 2,048 floor((U+1)/2)
D = 2,070 + 2,048 floor(V/2)
```

The compiler places the right controller using U and the left
packet using V. It prepares a blank gap by inversion through the
first two commands. No equality result is an input to this
preparation. A one immediately below X masks it from the gap
during emission. In the diagnostic run either new bit or both can
be substituted. The packet and the entire blank gap survive.

## Reading the result

Start the observer at the **fixed launch tick 1,473**. Ignore all
earlier rows. Watch sites −1, 0, 1 through their first nonzero
triple. Read 101 as equality. A first triple of 100 or 001 means
inequality. One more physical tick gives the complement of equality
at site zero. The [report proof](../../../Rule30/WatchHeadScaleReport.lean)
gives existence and uniqueness.

* The left packet starts at −D with a leading one. The right
  signal starts at H with value C. The interval between is blank.
* When D ≤ H, the first event is D−1 ticks after launch. The
  left site is one. The right site is one exactly when D=H and C=1.
  Equality of both quotient and parity is equality of U+1 and V.
* When H < D, the right signal may be zero. A finite check places
  a one no farther than ten sites past H. The gap between
  different lengths is at least 2,048, so the right side still
  arrives first. The first event is 001.

On D ≤ H the [receiver](../cascade/README.md) also presents the
result to its 18-cell gate. Starting with K and zero, the two
records at the output hold K XOR (NOT result) and result at sites
−6 and −5 eleven ticks after the first report. For H < D the
origin still gives the decision. The writer theorem does not apply.

## Retention and limits

A [14-bit suffix](../../../Rule30/WatchHeadScale.lean) of the controller
occurs nowhere farther right, even across joins of hidden records.
This lets a single-row decoder locate the moving register from
above, regardless of the data or signals below. The high marker
for U determines the initial placement. The same distance and
parity law as in [the four-register machine](../rates/README.md)
recovers all four complete amounts at any command boundary.

The hidden bank returns every 736 ticks. The finite stretch below
it, through the receiver, returns after a sufficient number of
period doublings. At the [specified returns](../../../Rule30/WatchHeadScaleRepeat.lean)
the initial U and V have each gained the same multiple of four.
Both A and B also grew. The next increment and the comparison
are valid on these larger values. The observer is translated by
the same amount as the receiver.

The repeated receiver retains the original quotient difference.
It does not inspect the extra common growth. Parity still selects
the increments of A and B. The full comparison controls a separate
writer under the stated length condition. A general return from
that writer to the register choices remains open. The observer
answers one arithmetic question per invocation. A
universal halting detector remains open.

Import [WatchHeadScaleRepeat](../../../Rule30/WatchHeadScaleRepeat.lean).
The namespace is `Rule30.HeadScale`.

| Modules | Main results |
| --- | --- |
| [Signature](../../../Rule30/WatchHeadScale.lean), [Panel](../../../Rule30/WatchHeadScalePanel.lean) | `last`, `Panel.parsed`, `Panel.payload` |
| [Input](../../../Rule30/WatchHeadScaleInput.lean), [Seed](../../../Rule30/WatchHeadScaleSeed.lean) | `Input.gap`, `Input.pick`, `Input.initial`, `Input.running`, `Input.exteriors` |
| [Launch](../../../Rule30/WatchHeadScaleLaunch.lean), [Channel](../../../Rule30/WatchHeadScaleChannel.lean) | `Mouth.send`, `Mouth.beacon`, `Input.launch`, `Input.changed` |
| [Report](../../../Rule30/WatchHeadScaleReport.lean), [Decision](../../../Rule30/WatchHeadScaleDecision.lean) | `Report.emit`, `Report.unique`, `Input.read`, `Input.report`, `Input.write`, `Input.altered` |
| [Return](../../../Rule30/WatchHeadScaleReturn.lean), [Repeat](../../../Rule30/WatchHeadScaleRepeat.lean) | `Input.replay`, `Input.full`, `Input.repeated_write` |

The [replay](watch_head_scale.py) uses a bytewise inverse compiler
and the ordinary Rule 30 runner. It checks each command boundary
through the detector window and samples the three sites every tick
from launch. The [tests](../../../tests/python/watch_head/test_watch_head_scale.py) include
both orderings, all changes of the two output bits on a tie, and
independent Python replay. The infinite returns use induction.
