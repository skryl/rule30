# A generated Queue promotion drives a recurrent NOR

The Queue program has four appendants, in order, empty, empty,
`0101` and `1`. The marked event is a one at the head in phase 1.
The detector checks **0011 at sites −2 through 1 on every tick**.
The motion, the NOR and the detector all evolve on the same
unedited Rule 30 trajectory.

## Direct board

Take a = 9+13n, n ≥ 0. Below a put the [Flare](COMPASS_QUEUE_FLARE.md)
background with phase 47 at a. Starting at a put the following
integer, lowest bit first, followed by a blank upper exterior.

    y = evolve(0x5668, 2*(launch(0, w) % 32))
    packed = (y << 18) | 0x16c78

Here evolve is the right-moving frame step x ↦ x xor ((x >> 1) or
(x >> 2)). The lower 18 sites are independent of the tape.
The upper ray has period two from a+27 in the moving frame.
After one tick the raw appendant bits `01011` occupy five
consecutive sites. The moving reader knows the instruction lengths
[0,0,4,1]. The [Fast clock](COMPASS_QUEUE_FAST.md) uses the input's
launch age for calibration. This reader remains external. The
stationary alarm uses no calibration, header or tap search.

For every tape beginning with `1`, the first Queue command takes
one strobe, or two physical ticks. The alarm fires **if and only if
the promoted head is marked** at that strobe. For any second bit b,
the moving tap at a+19 on tick one is b and the tap at a+20 on tick
two is its complement. At tick two the full rows for `10u` and `11v`
differ at just a+20, for arbitrary tails u and v. A single flip at
that time exchanges the two entire futures. The edit belongs only
to a separate diagnostic trajectory.

Starting with that same initial board, consider the two cells
a+8,a+9 at tick 11j+10, in increasing order.

| Initial tape | j = 0,1 | j = 2 through 7 | j = 8 | All later j | First alarm |
| --- | --- | --- | --- | --- | --- |
| Starts with `11` | 11 | 01 | 00 | Unneeded | 128+26n |
| Every other input | 11 | 11 | 11 | 11 | Never |

Each listed contact has the [physical NOR](COMPASS_QUEUE_FLARE_PORT.md)
lower half-line. Replacing the suffix from a+8 onward by **any**
continuation gives a first alarm after exactly 30+26n ticks if
the new pair is 00. Every other pair restores the entrance one
tick later and prevents any first alarm before 41+26n ticks.
The six isolated lows in the positive trajectory really occur
and fail. The permanent rejection uses a closed shield invariant.

The direct board has no false alarms for this source. Empty
inputs and trajectories with no mark are silent. Its converse
has an explicit counterexample. Input `01` has a marked first
successor, while this board stays silent. Only the first two
bits affect the direct layout.

## An unbounded family of prior writes

Take m ≥ 0, b a bit, t = 4(m+2). Use the source tape

    100b (1010)^(m+1) 1

The phase-3 instruction appends `1` just when b = 1. The remaining
blocks each append `0101`, and there is no prior mark. After t
source steps the tape is `1`, followed by that optional `1`,
followed by m+1 copies of `0101`. Popping its leading one promotes
a head from the appended data. The b = 0 branch continues making
a four-symbol write every four source steps forever.

The encoder uses only length, the final bit and the fourth bit
on long inputs. It installs the direct board at n = 8t for
those two symbols, then takes t ordinary predecessors with
blank upper exterior. Its finite data length is 34+103t, beginning
at site 9. The lower and upper exteriors are fixed. The encoder
does no search for a mark. The first t physical ticks represent
the prepared prefix at one tick per source step. From tick t
the ordinary moving Queue itself takes over. The prefix and the
calibrated moving clock have distinct timing conventions.

| b | First marked source step | Physical promotion | First pair 00 at a NOR contact | First alarm |
| --- | --- | --- | --- | --- |
| 0 | Never | t+2 | Never | Never |
| 1 | t+1 | t+2 | t+98 | 128+209t |

At promotion the single cell at 29+104t again exchanges the futures.
After promotion the negative branch has unboundedly many genuine
Queue launches for nonempty writes. Its detector stays silent.

During the prepared prefix a passive reader can recover m, b and
the exact step u from one row without a supplied time. Each candidate
has rightmost occupied site r = 41+103t+u. Compare the row with
that candidate over the finite interval [−134, 2(r+144)]. An input
too large to fit would still have a periodic wall over the candidate
end and the site 143 places beyond it, contradicting that end.
The left periodicity and right blanks extend any passing match to
the whole row. Positive candidates are then distinguished by the
first remaining alarm time. On negatives the first closed shield
prevents a later copy of a larger board. This search is separate
from the four-cell alarm.

The total encoder is proved correct on the displayed long family,
empty and single-symbol inputs, `10`, and inputs shorter than nine
starting with `11`. It is restricted to this source and family.
It does not detect arbitrary marked computations.

## Checks

Run the ordinary and single-change replays with

    python compass_queue_flare_nor.py --count 3 --diagnostic
    python -m unittest discover -s tests -p 'test_compass_queue_flare_nor.py'

The finite replay reports only the sampled horizon. Infinite
silence follows from the Lean proofs. The modules start at
`Rule30/CompassQueueFlareNorSource.lean` and culminate in
`Rule30/CompassQueueFlareNorResult.lean`. Useful statements in
`Queue.Flare.Nor` include `promoted`, `detected`, `vetoed`,
`exchange`, `recurringRead`, `correct`, `decoded`, `safe`,
`missed`, `free`, `generatedContact` and `unbounded`.
