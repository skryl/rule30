# Two input cells switch on a growing western word

A finite patch between fixed periodic backgrounds has an idle branch and
three active branches. One ordinary Rule 30 output distinguishes them.
On every active branch the interval that stores the word eventually
exceeds every fixed width, and the head keeps reading and changing the
word at arbitrarily late times. The finite word alone retains both input
bits and the elapsed time, even if its position is forgotten.

## Load and first decision

Start with the alternating stripe high at even sites to the west. Put
`110001110100111000` at sites 0 through 17 and repeat `101000` from
site 18 eastward. Replace sites `15+v,16+v` with d,q where v is zero or
one. Those two sites were both low. No other change is made.

Tick 4 converts the six-periodic carrier to blank, leaving a finite word
between the alternating west and the blank east. Read the word by dropping
all complete 01 pairs from site 1 eastward and all trailing zeros. Let i
count the dropped pairs. The word starts at site 2i+1, and it can be empty.
The head is the first incomplete pair after an uninterrupted western
stripe. A copy of the same four symbols deeper inside the word does not
qualify.

At tick 10, site 17 holds `d OR q`. This is an exact prediction of whether
the head will ever issue a 0010 command after tick 10. For v = 1, each
nonzero input pair also selects a different first exit.

| d,q | Tick 10 output | First 0010 after tick 10 | i | Exit |
|---|---|---|---|---|
| 0,0 | 0 | Never | | |
| 1,0 | 1 | 15 | 7 | Ready |
| 0,1 | 1 | 16 | 8 | Clear |
| 1,1 | 1 | 17 | 7 | High |

The output reports the branch. There is no external gate at tick 10
and no claim that the single reporting cell alone causes the future.

## The returning operation

At **every** 0010 command, let t denote its physical tick. The cell at
2i+3 goes high at t+1. At t+2 the original four sites hold 0000, i is
unchanged and the word has grown by two cells. The same site 2i+3 is
low at t+3, then site 2i+2 is high at t+4. Two cells at 2i+5 and 2i+6
of row t+2 determine the resulting movement.

| Cells at t+2 | Exit | New i at t+4 | Net width change |
|---|---|---|---|
| 00 | Ready, next head begins 00 | i+1 | +2 |
| 01 | Clear | i+2 | 0 |
| 10 or 11 | High, next head begins 110 | i+1 | +2 |

The new word recovers the complete previous word by four inverse steps.
On each live input the 0010 command recurs indefinitely at positions
arbitrarily far east of the starting site and arbitrarily far behind
the right light front. Growth need not be monotone between commands.
On the idle input the word alternates between a single 1 and empty.

## Why the active words are distinguishable

Reverse the normalized word with the [strip inverse](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripInverse.lean)
until its first ten symbols, low bit first and zero padded, encode
`0xf1` or `0x171`. Each live word at tick 4 has a certified ancestor
of this kind. Its next word fails the test. A later success would force
a success one step earlier by the [inverse gate](../stripe/), so the
first reverse hit is exact.

| v | d,q | Reverse steps from tick 4 | Ancestor length |
|---|---|---|---|
| 0 | 0,1 | 3 | 13 |
| 0 | 1,0 | 3 | 12 |
| 0 | 1,1 | 10 | 8 |
| 1 | 0,1 | 3 | 16 |
| 1 | 1,0 | 3 | 13 |
| 1 | 1,1 | 8 | 19 |

From tick 4+u the reverse scan takes exactly u plus the table entry.
At fixed v the length identifies the inputs and the number of reverse
steps determines u. A shorter scan returns no result. This is an
external decoding computation for valid active words, and it may take
arbitrarily long. The autonomous forward orbit has no dependency on it.
The same finite word cannot occur at two active ages, which forces the
word to leave every bounded set of widths. The existing strip bound
on runs avoiding retries then forces the recurring 0010 decisions.

## The finite enclosure

There is a second theorem for the [Valve](../stripe_valve/) field with
alternating backgrounds on **both** sides. For any required depth k,
positive number of separated 0010 operations and length of later
compiled command list, a common register size and offset suffice. Every
nonzero input executes at least that many deep operations during the
initial flight. Double zero executes none in the same certified interval.
The later compiled writes on the adjacent eastbound rays still work for
all four loads. After the flight, even double zero eventually has deep
western commands in this enclosure.

The unlimited carrier gives a permanent branch. The finite enclosure
gives an arbitrarily long one followed by the loaded gate. Both versions
leave open a reusable program that can address arbitrary stored data
and feed the result into the next instruction.

## Verification

* [Result](../../../Rule30/CouplerStripeIgnitionResult.lean) contains
  `Rule30.WriteChain.Ignition.ongoing` and `idle`.
* [Choose](../../../Rule30/CouplerStripeIgnitionChoose.lean) proves
  the two-site choice and its effect. [First](../../../Rule30/CouplerStripeIgnitionFirst.lean)
  certifies the three different first exits.
* [Decode](../../../Rule30/CouplerStripeIgnitionDecode.lean) proves
  recovery of the active load and age. [Repeat](../../../Rule30/CouplerStripeIgnitionRepeat.lean)
  proves `together` for the finite enclosure.

    lake build Rule30.CouplerStripeIgnitionResult
    make orbit_fast
    python3 -m unittest tests.python.coupler.test_coupler_stripe_ignition
    python3 -m research.coupler.stripe_ignition.coupler_stripe_ignition --ticks 1024

The independent forward replay through tick 1024 found 120 to 132
complete tests and final widths 618 to 647 on the six active settings.
All three exits occurred on each. This is finite evidence for exit
diversity. The infinite theorem requires recurrence of the test and
proves its conditional action, without requiring that each exit recur.
