# All pending Echo letters on one row

At one common tick of [Echo](../counter_race_pair_tag_shift_echo/README.md),
the entire set of second-generation payloads is in the ordinary FIFO.
There is a distinct raw Rule 30 contact for each one on that row.
Every assignment to those contacts is possible on each branch.
A flip at a contact reverses its own eventual V report and preserves
all preceding V reports.

There is also an exact way to change the whole pending message in
a diagnostic copy. On that one row, replace a bounded strip with
the corresponding strip from a different payload. From then on,
the same observer reads the new payload. All other source items
are preserved, as are the clock and the fixed halt alarm.

## Where the items are

Use the [Echo table](../../../Rule30/CompassGrowthCounterRacePairTagShiftEchoSource.lean)
and its geometry. The message has `m+1` bits, the initial tape has c
pairs, D is `22c`, and X, Y, Z are the three data stations separated
by D. Use `s = 1` on the marked branch and `s = 0` otherwise.

Consider the row at `M = D+22m+13`. The final U report has just
occurred at M−1. The first V report is still in the future.
After `6(2c+2m+1)` ordinary source commands, item j has

* zero-based queue offset `12(c−m−1+j)+4+s`,
* physical site `Y+22(m−j)+12` on row M,
* V report at tick `2D+22j+1`.

The raw bit at the contact can have a different polarity from the
logical bit. The conversion is a triangular bijection. Holding the
preceding message bits fixed, changing bit j reverses its own contact.
The physical reason is that two input histories agreeing through
time `22j` at X must agree strictly east of `X−22j−1` on the input
row. A discrepancy at the next sample determines that rightmost
difference. Its position at M is exactly the displayed contact.
This also explains the single-flip effect. Later contacts can depend
on earlier values.

`triangular` works at every common time. `realizes` and `unique`
prove the constructive inverse for the zero-filler encoder.
`every_pattern` connects that inverse to the live source items
and their single-cell tests. `every_width` supplies a sufficient
geometry for arbitrary width.

## Exact queue mutation

The second diagnostic takes two valid runs with a common geometry
and branch. It replaces the sites

```
Y+11 through Y+22m+13 inclusive
```

on row M of the first run with their values from the second run.
This is `22m+3` sites. No further change is made. X and Y have
closed their latches already. The entire remaining burst at Z comes
from the new strip, by a cone argument. The clock agrees with the
original through exhaustion on the finite branch and forever on
the infinite branch.

`swap_report` proves agreement with the first source before the
rewrite and the second source afterwards, including idle ticks.
`exactly` proves that at the transition the two ordinary queues
differ precisely at the named offsets whose payloads differ.
`normal` verifies ordinary pop-and-append at every other transition.
`arbitrary_rewrite` combines command reports, the queue difference
and the stationary alarm outcome.

The simultaneous contacts and their assignments use unedited runs.
Flips and strip replacements test the role of those contacts. A
single flip need not preserve subsequent gates. The precise whole
message change requires the strip replacement. No component of
the unedited system performs that replacement autonomously.

## Example

For n = 1 and five bits the common row is 321. The practical
sampled calibration attains raw vector `10101` with logical
message `11000`. The unmarked offsets and sites are

| j | Queue offset | Site | V report tick |
| --- | --- | --- | --- |
| 0 | 64 | 1723 | 441 |
| 1 | 76 | 1701 | 463 |
| 2 | 88 | 1679 | 485 |
| 3 | 100 | 1657 | 507 |
| 4 | 112 | 1635 | 529 |

Replacing the strip with the one for logical message `00110`
changes 49 of the 91 sites. The ordinary tape changes only at
offsets 64, 76, 88 and 100. The two alarm dates remain 756 and 759.
The small replay checks the raw bijection exhaustively through
width five. It uses the prefix-only filler search from Echo.
The arbitrary-width Lean proof uses the full edge return bound.

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckResult
python3 -m research compass_growth_counter_race_pair_tag_shift_echo_deck 10101 --donor 00110
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_echo_deck.py'
```
