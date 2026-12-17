# Prompt and arbitrarily late Grid reports

[Order](../strike_grid_order/README.md) and
[Growth](../strike_grid_growth/README.md) already have one
stationary, all-tick spatial Plate. The following observers work on
those **same orbits**, also including Uniform. All paths are fixed
functions of the raw tick, independent of input, program choice and
previous samples. The path carries timing information. A moving
observer is a different readout from the stationary Plate.

| Readout | Footprint | Motion | Reports on a halt |
|---|---|---|---|
| Plate | 118,695 cells | Stationary | One to seven |
| [Prompt](../../../Rule30/PentaTollEastStrikeGridFifoEchoPrompt.lean) | Three cells now, two next tick | Periodic between −8 and −7 | Exactly one |
| [Echo.site](../../../Rule30/PentaTollEastStrikeGridFifoEchoPath.lean) | One high | Unbounded jumps | One prompt hit and infinitely many late hits |
| [Step](../../../Rule30/PentaTollEastStrikeGridFifoEchoAlarm.lean) | Four cells now, two next tick | At most two cells per tick | Infinitely many late hits |

Each positive test certifies halting. On a nonhalting input all four
stay silent at every raw tick.

## Selecting the final pin

Let L be the number of printed slots before terminal reporting begins.
For Growth and Uniform this is the original length. For Order this
includes unused optional slots. The total number of slots is the
first multiple of seven strictly greater than L. Check site −8 at
ticks congruent to 3,215,284 modulo 3,670,016. These visits occur at
offset 69,556 within slots numbered 6 modulo 7. Exactly one of the
one to seven terminal slots is visited. After that, the protected
14-tick field is low at this phase forever.

[Echo.Ended.one](../../../Rule30/PentaTollEastStrikeGridFifoEcho.lean)
proves that a halted input gives exactly one selected high, at

    p = 3670016 * floor(L / 7) + 3215284.

This is 19 ticks after the last Plate report. At this high, sites
−9 through −6 are precisely 0111. [The packet proof](../../../Rule30/PentaTollEastStrikeGridFifoEchoSix.lean)
checks the actual second command in the launch. Arbitrary changes
from site 8 eastward at startup preserve this result.

## How the five-tap readout works

At each tick the center is −8 if the tick is odd or belongs to
the selected residue above. Otherwise it is −7. Read 011 from one
site left of center through one site right. Then read 10 starting
at the new center one tick later. Rule 30 forces 10 at the old
center and its right neighbor. Either move by one cell would
contradict the second sample. Thus only the two pauses can match.

The earlier pause ends at the selected residue. A match there would
force 10 at the selected pin and its neighbor. A high pin instead
has 11 at those sites. This excludes the earlier pause, leaving the
single exact prompt hit. The footprint over all time is contained
in sites −9 through −6.

## Two late observers

The ordinary edge is at site 8 + t. The first d rays behind that
edge have period dividing 2^d, with no transient, by
[Cascade.prefix_period](../../../Rule30/Cascade.lean). This repeats the real
contact at tick 2^d + p, around center 2^d − 8. The late readers
require the specified blank right exterior.

[The jumping path](../../../Rule30/PentaTollEastStrikeGridFifoEchoSource.lean)
visits −8 at direct dates. At other ticks write t = 2^d + u with
d = floor(log₂ t). When u is a candidate direct date and d > u + 16,
it visits 2^d − 8. Otherwise it stays ahead of the edge. The only
hits are p and every 2^d + p with d > p + 16.

[The bounded-speed path](../../../Rule30/PentaTollEastStrikeGridFifoEchoStep.lean)
selects one candidate per sufficiently large epoch. Let
k = d − 2^floor(log₂ d) and q = 3670016 k + 3215284.
Every possible q occurs at infinitely many exponents d. When
d > q + 17, subtract the following lag from t − 8 to obtain the
center. Use zero lag in other epochs and at startup.

    u ≤ q      min(2u, q)
    u > q      max(2q + 2 − u, 0)

The center moves −1, 0, 1 or 2 cells per tick. Only the requested
sample has speed zero. Read 0111 from one left of center through
two right and 10 from the new center at the next tick. The extra
high in the first word forces one more low in the next frame,
excluding motion by two cells. A match therefore occurs exactly
at translated copies of the terminal pin with q = p. The path
always stays within floor(log₂ t) + 8 of site t.

The waiting times are enormous. For L = 0 the direct hit is at
3,215,284. A six-tap return occurs at 2^4194304 + 3215284. The
proof uses exact dyadic periodicity. The replay verifies the path
arithmetic and finite neighborhoods without evolving that many ticks.
These recurrences preserve a past event. They do not create new
source decisions after the precomputed final slot.

## Reproduce

```sh
python -m research penta_toll_east_strike_grid_echo 00110 --verify-address
python -m research penta_toll_east_strike_grid_echo 00011
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_echo -v
lake build Rule30.PentaTollEastStrikeGridFifoEchoPrompt
```
