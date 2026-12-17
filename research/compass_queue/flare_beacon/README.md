# A second generated Queue symbol at a fixed detector

Beacon puts a generated Queue head directly in a literal eight-cell
detector. At any fixed program size, changing **one cell of the
initial Rule 30 row** changes the input from 10 to 11. The first
alarm on 11 occurs at the marked launch itself. On 10 the detector
stays silent forever. There is one preparation length for both inputs.

A second construction sends that generated bit west across an
arbitrarily long periodic region to the usual four-cell Flare alarm.
It uses an input-dependent inverse strip. The two preparations
answer different questions.

| Property | Direct detector | Westward relay |
| --- | --- | --- |
| Every-tick test | 10100001 at sites 6 through 13 | 0011 at sites −2 through 1 |
| Initial input difference | One physical cell | Same high-ray bit plus a different lower strip |
| Preparation depth | T on both inputs | T on both inputs |
| First alarm on 11 | T | T + 15 + 26n |
| Any alarm on 10 | Never | Never |
| Flipping the generated head at T | Suppresses the current hit | Suppresses the entire return forever |

Both read the same raw table with the same command durations.
All detector patterns are in increasing site order.

## Three prior commands

For any natural k take the four appendants (1, 1, 0ᵏ, ε), marking
a one in phase three with phases numbered from zero. Give the
machine the two symbols 1b. Each of the first three commands is
live and unmarked.

| Command index | Input 10 | Input 11 |
| --- | --- | --- |
| 0 | 10 at tick 0 | 11 at tick 0 |
| 1 | 01 at tick 770 | 11 at tick 770 |
| 2 | 1 at tick 818 | 11 at tick 6930 |
| 3 | 0ᵏ at tick 946 + 1024 B | 10ᵏ at tick T |

Here B is `Queue.body (0ᵏ)` and T = 7058 + 8192 B. Increasing k
makes T unbounded. The number of earlier commands in this example
is exactly three. There are three nonempty writes on 11 when k > 0.
The first generated one is consumed by command two. The second
generated one reaches the head at command three and qualifies there.
On 10 only zeros remain, including the empty case at k = 0.
The negative command-three launch is earlier than T. Its state
at the comparison time is not asserted to be another launch.

The raw reader uses period two, an installed header whose low
bits read 11 followed by zeros, supplied lengths [1,1,k,0], and
the ordinary starting age `launch 0 (input b)`. It reads complete
tapes, fetches the appendants from the orbit and reconstructs the
positive waits. It remains an external reader. Neither physical
detector consults this reader or the time.

## Direct geometry and interventions

Put p = 6 − T. The increasing-site bits of the initial ray starting
at p are packed low bit first as 0x17b9583 XOR (b times 2048), with
blank continuation. The input site p + 11 is tap four. The site p
is tap ten, which moves to physical site six at time T.

The moving high-ray map z ↦ z XOR ((z >> 1) OR (z >> 2)) has
period 4096 on each installed ray. The comparison time has constant
residue 2962. The last 17 pre-contact windows exclude the detector
word by a finite calculation. Earlier windows end in a blank cell.
At T the eight cells read 00100001 on 10 and 10100001 on 11.
Every neighbor in the detector agrees. For all later times on 10
a closed nine-bit invariant excludes the positive pattern.

The common western strip comes from a single inverse calculation
of depth T using the zero-input ray. Its length and bits depend
only on k. The other board is a literal one-cell flip at p + 11.
Thus changing that input cell exchanges the two entire ordinary
runs, including permanent silence in the negative direction.

There is also a diagnostic after the first two writes. At tick 6930
on 11 the Queue contains two generated ones. Change tap ten at its
then location p + 6930. This is the data position of the generated
tail. Through tick T − 1 the whole detector agrees with the
unmodified run. At T the first bit alone changes in the window, and
the original reader admits no marked parse. The proof allows any
additional damage farther west. This intervention does not certify
a replacement full tape or indefinite silence after T. For k = 0,
flipping just the marked head at T on the direct board produces
another hit 53 ticks later in the replay.

## A seven-cell westward sender

For any positive n put a = 6 + 13n. Suppose the row below a is the
Flare wall in phase 18 and the sites starting at a read **b010000**.
Every site beyond those seven is free.

* With b = 1 the front enters the existing `Wave` invariant after
  six ticks. Its first 0011 at sites −2 through 1 is at tick
  15 + 26n. Each additional 13 sites costs 26 ticks.
* With b = 0 it enters the stationary shield in two ticks. The
  four-cell alarm stays absent forever.

`Beacon.Relay` proves this independently of the Queue. The
application chooses n = 3T + m + 1 for arbitrary m. It places the
ray at a − T and computes its own lower inverse strip for each b.
At T both arrivals have the same entire lower wall and the same
six neighbors of the generated head. Backward propagation of the
wall excludes every earlier four-cell alarm. Flipping that head
on 11 removes every possible marked parse and permanently silences
the return. The opposite edit on the silent branch causes a return
at the exact predicted delay.

There is a reason for the extra initial difference. For these
specific high rays and common time T, having the phase-18 wall
right up to a at arrival forces the cell at a − T − 2 on the
initial row to be the complement of b. This follows by checking
the rays with two extra cells and using rightmost-difference
propagation backwards. It rules out a common lower strip for this
particular placement. Other senders and other rays remain open.

The westward distance can grow without bound across installations.
It is chosen before the run. The proof gives one prepared sender,
with no claim that infinitely many moving heads revisit a finite
set of sites on one fixed placement.

## Scope and reproduction

The pair 10 and 11 has a source-step simulation for each geometry.
The encoding reads the second symbol with zero default. Its
additional correctness theorem covers every all-zero tape,
including empty input. This projection cannot handle arbitrary
words. For example 01 projects to one but never reaches the mark.

The Lean entry point is
[CompassQueueFlareBeaconBoundary.lean](../../../Rule30/CompassQueueFlareBeaconBoundary.lean).
The clock family in `BeaconClock`, the sender in `BeaconRelay`
and the proof `Beacon.lost` for a damaged row are reusable without
choosing either board.

    lake build Rule30.CompassQueueFlareBeaconBoundary
    python -m unittest discover -s tests -p test_compass_queue_flare_beacon.py
    python -m research compass_queue_flare_beacon 0 --west
    python -m research compass_queue_flare_beacon 1

The full replays benefit from `preload_fast` and `orbit_fast`.
The k = 0 relay with m = 0 puts the sender at 275281 and first
returns at 557623. The k = 1 direct alarm occurs at 39826.
The executable checks finite traces. The perpetual exclusions
follow from the Lean invariants.
