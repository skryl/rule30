# Input-dependent carriers for the cyclic tag queue

[Queue](../overview/README.md) normally puts every input for a given program
on one trajectory. This makes it impossible to recognize different
answers by asking whether a fixed finite word occurs anywhere on that
trajectory. The splice construction gives an extra degree of freedom.
An arbitrary finite word can be installed immediately below any fixed
number of retained taps. All inputs use the same period-five left
background and blank right background. The cyclic tag transition law
and marked instruction test still hold after recalibrating the taps.

**The marked instruction test still uses an external observer.**
The choice of seed affects the observer's reference bits and addresses.
Its comparison bands grow without bound. A fixed local alarm remains
open. Different seeds need not have different languages of finite words.

## Why the clock survives

Write \(H^t x(i)\) for the ordinary Rule 30 cell at site \(i+t\)
at time \(t\). A step sends \(x_i\) to \(x_i\) XOR
\((x_{i+1}\text{ OR }x_{i+2})\). Changing a lower ray preserves
every higher ray forever. The highest difference between two rows
also persists at that ray.

Choose the cut at an original Queue tap \(k\). Keep every cell from
there upward, including the program header. Install an arbitrary finite
payload directly below the cut at the reference phase. Below the
payload put the repeating word **11100** in increasing site order,
starting each repetition at the same residue as the payload's left end.
Its outward encoding is **00111**. This tail translates two rays to
the right per step of \(H\). At any offset \(t=P2^j\) the far left
of the board therefore changes, since the Queue strobe \(P\) is a
power of two. There is an explicit changed ray at least \(2t\) below
the edge, beyond any influence from the payload or header.

At offset \(P2^j\) find the highest changed ray by finite search.
That ray is the new tap \(j\). The change persists between every
pair of phases separated by that offset. Doubling the offset cancels
the change at the old tap, so the taps strictly descend. All taps
through \(k\) agree with the original installation. The finite band
strictly above tap \(j\) through the source returns precisely at
multiples of \(2^j\) strobes. This calibration works more generally
whenever a witness of change at each dyadic offset is supplied.

## What the observer sees

For the aligned reference seed, read a tap as the cell XOR its seed bit.
To detect clearance, compare the whole band to its seed values. The
same first-clearance waits now distinguish one, zero and empty. Scanning
to the empty marker, counting the selected header entry's clearances
and waiting for the saved band's first return implement the original
append. The observer receives the calibration seed. The physical row
evolves continuously by Rule 30 and receives no updates from the observer.

For any fixed effective payload map \(f\), take the seed with payload
\(f(w)\) and run it to the usual launch \(t=P(\mathrm{body}(w)+1)\).
If the payload starts at \(a\), the finite installed patch starts at
\(a-3t\). This leaves the outward phase of the period-five tail fixed.
The default replay uses \(k=0\) and \(f(w)=w\).

All the following results are in `Queue.Splice`.

| Lean module | Main result |
| --- | --- |
| [SpliceTap](../../../Rule30/CompassQueueSpliceTap.lean) | Finite calibration, persistent differences and unchanged early taps |
| [Splice](../../../Rule30/CompassQueueSplice.lean) | Exact periods, polarities and clearance times, including shifted phases |
| [SpliceWall](../../../Rule30/CompassQueueSpliceWall.lean) | A concrete changed site for every arbitrary payload |
| [SpliceContact](../../../Rule30/CompassQueueSpliceContact.lean) | Unique pop, including the empty case |
| [SpliceExtend](../../../Rule30/CompassQueueSpliceExtend.lean) | Exact end search, appendant delay and saved-band return |
| [SpliceRun](../../../Rule30/CompassQueueSpliceRun.lean) | `transition` for arbitrary cyclic tables and `markedStep` at each step |
| [SpliceEncoding](../../../Rule30/CompassQueueSpliceEncoding.lean) | `encoded` and `observer` for the two fixed exteriors |

## Replay and false alarms

```sh
python3 -m research compass_queue_splice --steps 3
python3 -m research compass_queue_splice --steps 3 --payload 1011001
python3 -m unittest discover -s tests -p test_compass_queue_splice.py
```

On the single rule appending zero and input one, the two payloads put
tap three at rays \(-23\) and \(-31\). They give different saved bands,
yet both runs consume one and then zero and report empty. The three
events end at ticks 2112, 3648 and 15936. The replay checks calibration
and observation windows against a separate ordinary Rule 30 runner.

There are already many false candidates for an intrinsic alarm.
On that same rule with input zero the marked one never occurs. In
the default installation, the original finite patch's absolute site
interval contains all 4096 spatial words of length twelve by tick 88
and all 4096 temporal words of length twelve by tick 103. This finite
replay excludes every free spatial or temporal word of length at most
twelve as an alarm for that layout and rule.
