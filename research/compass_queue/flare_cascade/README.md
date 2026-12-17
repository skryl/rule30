# Three live Queue taps distinguish a perpetual writer

For the cyclic program (100, 1, ε), mark a one at phase two.
`Cascade.correct` proves the stationary 0011 criterion on **every
finite initial word**, including short and empty words. Its
positive-duration simulation uses the actual moves of a loaded
period-32 Queue. A simple pair of length 3n+3 for any n ≥ 2 shows
why the three physical inputs matter.

| Input | Source dynamics | Stationary alarm |
| --- | --- | --- |
| 100 (100)^n | Returns after three steps and writes 100 forever | Always dark |
| 110 (100)^n | First mark at step 6n + 14 | First 0011 at the prescribed tick |

The two entire initial rows differ at exactly one cell, Queue tap 4.
The positive source completes two full passes before its first mark.
Writing A = 100, its successive tapes are

    110 A^n   →   A 1 A^n   →   A A 1^n.

The third tape starts in phase one. After another seven steps its
head is the second one of the final run, in phase two. The first
two passes take 3n+3 and 3n+4 steps. This gives the stated time.
`Cascade.generated`, `forever`, `trigger` and `paired` check the
source states, raw reading and single-cell change.

## Why the criterion works

Let N be the input length. A mark occurs precisely when at least one
input one occupies phase one or two, or N is nonzero modulo three
and the input contains a one. Thus a nonblank unmarked tape has
length divisible by three and ones only at phase zero.

Track the phase at which the next appendant will begin. Popping a
zero leaves that phase unchanged. Appending 100 leaves it unchanged
too. Appending 1 advances it by one. If the append phase is two, the
next active one already marks or generates a phase-two one. If it
is one, a phase-zero write creates a future phase-one write. At
append phase zero, a phase-one write starts the same progression.
The remaining case with no phase-one or phase-two ones preserves
the unmarked condition forever. The proof gives the explicit upper
bound 13N + 12 source steps on the first mark when one exists.

## Physical circuit

Write abc for the first three bits, padded by zeros for shorter
words. Place the 40-bit word

    0xf313b048bf XOR (2048 a + 32 b + c)

in increasing site order, low bit first, starting at i+8 where i
is the [switch](../../forward_loom/switch/README.md) register entry site.
This puts ¬a, ¬b, ¬c at the actual Queue taps 1, 4, 7. Every other
cell of the entire row is independent of abc at fixed length and
suffix. For every input abc u, the three bits arise from one
calibrated upper ray 0xf310e6c9ff advanced through 32 times the
launch age modulo 256. The raw moving table reads 1001 with
appendant lengths 3, 1, 0.

At tick 22 sites i+4 and i+2 hold ¬(a ∨ b ∨ c) and b ∨ c.
The empty prefix 000, the prefix 100 and all six remaining prefixes
therefore select three distinct register states. The controller
receives only N and the suffix after abc. Its first gate accepts
the third state, accepts the second if N is nonzero modulo three,
and rejects the first. Each suffix bit supplies one transformation.
An input one forces acceptance if its phase is nonzero or N is
nonzero modulo three. All other suffix commands preserve the state.

With k initial identity transformations the first reporting tick
on sites −2 through 1 for a positive word is

    21736 (k + max(0, N−3) + 2) + 38.

For ordinary replay k = 0. For the full simulation use
k = 2^(120N + 108), a conservative length-only bound. The same
register bits persist through those identity transformations.
`Cascade.chronological` proves that the marked Queue launch precedes
the first data command and hence the first stationary alarm. The
circuit samples the three taps at tick 22. Its later report predicts
the outcome from those bits and the suffix. It does not sample the
generated head at its later launch.

## Checks

Import `Rule30.CompassQueueFlareCascadePair`. Run
`python -m research compass_queue_flare_cascade` to replay all eight short
rows at k = 0. Six ring at 43510. The tests compare all 8191 inputs
of length at most 12 against the cyclic source. They also replay
the exact light cones for 100100100 and 110100100. The latter rings
at 173926. Permanent rejection is established in Lean.
