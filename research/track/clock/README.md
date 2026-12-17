# A halt detector that needs only the command clock

Give a listener one unlabelled pulse at each command start on the
eight-phase Rule 30 Queue. Equivalently, pulse at each [Walker
read](../../forward_loom/spur/README.md). Count ordinary Rule 30 ticks between
pulses, modulo seven. The listener receives **no data bits**. It
needs no payload, input length, current phase or spatial address.

[Lean verifies](../../../Rule30/TrackClockHalt.lean) this detector for every
compiled two-counter program, both
[fixed eight-rule interpreters](../../double_relay_bobbin_track/overview/README.md)
and [Script](../../../Rule30/TrackClockWheel.lean).
The same listener handles all of them.

**The pulses are still external.** The schedule comes from the
existing moving Rule 30 reader. It still consults actual Rule 30
bits, locates the samples and maintains unbounded integers. These
are gaps between genuine command dates, not a fixed-rate metronome.
A stationary physical device emitting one pulse per command on
the same orbit remains open.

For the nonerasing interpreter use the [repeating halt
detector](../clock_repeat/README.md). It can reset after arbitrary
breaks between listening attempts.

## Listen to the gaps

1. Start on the first pulse. Set the timer to zero.
2. On the next pulse, mark the elapsed gap if the timer reads 0, 1, 2 or 4.
   Reset the timer.
3. Fire if this gap and those 10 and 20 gaps earlier were all marked.
   Keep the most recent 20 marks. Before the first gap they are all zero.

[Window](../../../Rule30/TrackClockWindow.lean) proves the finite shift-register
update. Missing or duplicating a pulse can break synchronization.
The first pulse may have any time origin. [Launch](../../../Rule30/TrackClockLaunch.lean)
proves that switching *all* pulses from command starts to the Walker
reads preserves every individual decision.

## Three bits when counting from the first command

[Wheel](../../../Rule30/TrackClockWheel.lean) uses another property of the
compiled queues. One guaranteed triple starts at phase 2, then
visits 4 and 6. Count gaps modulo eight starting at zero. Keep
three Boolean flags A, B and Z, all initially false. Let x indicate
whether the timer marks this gap.

| Gap phase | Update |
| --- | --- |
| 2 | Save x in Z. |
| 4 | Replace A by Z and Z by (old A AND x). |
| 6 | Fire on B AND x. Then replace B by Z and clear Z. |
| Others | Leave the flags unchanged. |

Only the counter and timer need updating on other phases.
Across a group boundary only A and B are live. The listener uses
no instruction table. It trades the larger window for the need
to count from the correct initial phase.


## Why this works

Number commands and gaps from zero. S is the panel spacing, a power of
two. Let L be the queue length before command k. Read an appendant v
as a base-eight number B(v), replacing lows with 4 and highs with 6,
first digit least significant.

| Head | Gap to next command start |
| --- | --- |
| 0 | `S · 3 · 8^k` |
| 1 | `S · (8^k + 8^(k+L) · B(v))` |

Between reads, add `S · 21 · 8^k` to either gap. The extra term
vanishes modulo seven. All powers of eight reduce to one. Thus
`B(v) ≡ 4·length(v) + 2·ones(v)` modulo seven. The two groups of
residues are preserved by doubling. This removes the need to know S.

| Command | Gap divided by S modulo 7 | Gap modulo 7 | Mark |
| --- | ---: | --- | --- |
| Any low | 3 | 3, 6, 5 | No |
| High in 0, 1 or 4 | 2 | 2, 4, 1 | Yes |
| High in 2 or 3 | 0 | 0 | Yes |
| High in 6 or 7 | 1 | 1, 2, 4 | Yes |
| High in 5 with payload length n | 3−n | Depends on n and S | Sometimes |


[Gap](../../../Rule30/TrackClockGap.lean) excludes every low at an actual
command. A triple of marks would therefore give three actual highs
at indices j, j+10 and j+20 on any infinite run. The
[three-high theorem](../../double_relay_bobbin_track/three/README.md) excludes
this on every nonhalting input.

If a compiled input empties at H, there are real highs at
H−30, H−20 and H−10. Their phases are 2, 4 and 6.
[Mark](../../../Rule30/TrackClockMark.lean) proves that all three qualify.
The last interval closes at H−9, with nine commands still to go.
Losing some phase-5 highs cannot remove this witness.

## Reproduce

```sh
lake build Rule30.TrackClockWindow
python -m research track_clock 00100 00000
python -m research track_clock 00100 00000 --aligned
python -m research track_clock 00100 00100
python -m unittest discover -s tests -p test_track_clock.py -v
```

The first example receives hits at pulses 171, 181 and 191 before
exhaustion at 200. The second returns to its initial source state
every 192 commands. The three-bit listener fires at 191 on the
first example. The Python replay computes exact pulse dates
from the source trajectory. The tests independently reconstruct the
dates from every full queue. Lean relates those dates to the
external one-cell reader on the actual Rule 30 orbit.
