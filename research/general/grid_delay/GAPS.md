# Where the next operation happens

The [five-one experiment](FIVE.md) has a short repeating controller
and a sequence of storage cells reaching arbitrarily far west in the
moving frame. A level is the index of a storage cell, starting at zero.
At tick t the cell on ray r is the physical site `t+r`. The level
addresses begin

| Level | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Ray | −3 | −4 | −12 | −13 | −16 | −20 | −22 | −23 | −25 | −29 |

At every positive tick with three highs on rays −1 through 1, look
west from the marker and skip the zeros. The first high is the
active address. Changes to physical data can change this address.
Two ways to see the change are to follow one address to its return,
or to compare the current row against a pattern eight ticks before
the next marker.

## Waiting for an address to clear

Take the first high and remember its offset. Wait for the first
later marker at which all cells strictly between the marker and
that offset are low. At that moment find the first high again.
The next high lies strictly farther west in the moving frame.
The read rule uses only the old offset and the current row. The
time and the spatial extent of the search are unbounded.

For example, starting at tick 408 gives

| Tick | Active level | Active ray | Wait for the next reading |
| --- | --- | --- | --- |
| 408 | 0 | −3 | 8 |
| 416 | 2 | −12 | 32 |
| 448 | 3 | −13 | 64 |
| 512 | 6 | −22 | 512 |

In the last jump, rays −14 through −21 have all been skipped.
Changing **just one** of these bits at tick 448 redirects the
reading at tick 512 to the chosen ray. It leaves the starting
address and the entire wait unchanged. [Five.redirect](../../../Rule30/GridDelayFiveHead.lean)
proves this for any skipped interval. This change is a diagnostic
copy. The original progression comes from five ones and no edits.

The earlier value of the next storage bit explains the branch more
directly. If the current level is j, write `P = 8 × 2^j` and
`q = tap(j+1)`. At tick `t−P` the bit on q already determines
whether the jump from t will reach level j+1. Low means it will.
High means it will skip farther. That bit and its complement
separately control the neighboring cell at the two ends of this
interval. [Five.independent and Five.landed](../../../Rule30/GridDelayFiveChoice.lean)
establish the response for either value, allowing arbitrary tape
west of q.

### Arbitrary finite paths, simple infinite paths

Every finite strictly increasing sequence of levels occurs over and
over on the same five-one orbit. Any prescribed finite word on the
deeper taps can accompany the last reading. This is
[Five.itinerary](../../../Rule30/GridDelayFiveRoute.lean). It
selects *when to see* a sequence on the running orbit. There is no
input field for choosing which sequence should execute.

The time formula explains the limitation. The elapsed time P is
exactly the value of the least significant set bit of t. In binary,
the next time is `t + (t AND −t)`. After finitely many such
additions the result is a power of two. From there every step
doubles the time and advances one level. [Five.stabilizes](../../../Rule30/GridDelayFiveLimits.lean)
proves this eventual behavior for every infinite path under the rule.
No arbitrary infinite branching follows from the finite paths.

## A pattern that forms and clears in eight ticks

No previous address is needed to predict the next ordinary marker
eight ticks ahead. Use a fixed reference row. Its five eastern ones
agree with the original seed and its western tail has one high at
every sixth site. The finite transition between them is specified
exactly in [Five.prior](../../../Rule30/GridDelayFivePattern.lean).
At a marker, find the greatest ray where the current row differs
from the reference. That is the next marker's active address.
The proof uses two facts. After eight ticks the reference row
becomes the seed, and a rightmost difference between two rows
persists on the same ray forever.

The reference is used for comparison. **It is never placed in the
initial row.** Segments of this periodic pattern of unbounded length
form on the actual five-one orbit.

Let `s(r)` be 1 for `r mod 6 = 2` and 0 otherwise. Suppose the
`16 + 4n` cells immediately east of i match s. The cell at i is
arbitrary. Put `d = x(i) XOR s(i)`, where x is the row now. In
[Five.action](../../../Rule30/GridDelayFiveErase.lean), this finite
condition alone guarantees the following sequence.

| Elapsed ticks | Effect |
| --- | --- |
| 7 | Ray i reads `NOT d`. The next `2 + 4n` rays east are all high. |
| 8 | Ray i reads d. The next `4n` rays east are all low. |
| 8 through `8 + 2n` | The bit d controls n consecutive two-tick gates on the three neighboring cells west of i. |

Each two-tick gate toggles the nearest bit p by d on the first
tick. On the second tick p and the next bit q have both returned
to their original values. The third bit z has become
`z XOR (d AND (p = q))`. Setting just the boundary bit to the
other value changes d. The proof needs no assumptions about the
rest of the row.

### The generated data survive

Choose a burst length n, a number b of deeper taps and an elapsed
time at which to sample those taps. [Five.generate](../../../Rule30/GridDelayFiveRegenerate.lean)
gives a sufficient depth `j ≥ 34 + 4n`. At this depth either
command d and every assignment to the next b taps occur together
with the regenerated stripe, each infinitely often. The sample
can come before, during or after the burst. Changing the sample
time can change which occurrence realizes the requested word.

For a fixed command, distinct lower words remain distinguishable
on the interval containing their differing cells. Their rightmost
difference stays on its original ray. This is a preservation of
information. Individual cells in the interval can change.

The sharper bound in `Five.generate_at` uses the actual address
instead. The [tests](../../../tests/python/general/test_grid_serial.py)
observe the generated stripe at ray −43 in the first eight visits
to level 16. Together with the command bit, two further taps exhibit
all eight assignments at each of six fixed delays. The same tests
exercise the address rule and all four-level paths among levels 0
through 7.

See [the serial register](SERIAL.md) for a smaller calculation with
a fixed-size marker and explicit bit reuse.
