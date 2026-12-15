# One changed cell reverses every remaining test

Use [Drum](FORWARD_LOOM_DRUM.md) with header bits a = 0 and b = 1.
Split the arbitrary payload into a processed prefix u and an unread
suffix v. The split may be at any frame boundary. In a separate
diagnostic run change one cell of the moving pulse from zero to one
on its last Turn before v. Use only ordinary Rule 30 thereafter.

The first mark moves by exactly

    1401 × (number of zeros in v − number of ones in v) ticks.

The first loss of the stationary clock at site zero moves by the
same amount. The edit can advance the alarm, delay it or leave its
time unchanged. The effect is unbounded in both directions. The
physical patch was installed once with the original payload. The
edit is a diagnostic intervention outside the unedited simulation.

## A change before the first unread test

Let n be the total payload length and h the number of ones in u.
The edited tick and absolute site are

    t = 2242 + 3816 n + 26721 |u| + 306 h
    j = 90 + 12609 n + 34965 |v| + 2535 + t

They are independent of all unread values. At that tick the site
holds the first mismatched bit of a zero pulse entering N, with
the first cold value restored by the edit. A normal crossing takes
980 ticks and sends one into the remaining literal groups. The
edited crossing takes 954 ticks and sends zero. The 26 saved ticks
cancel the 26 extra ticks of the final erase. Each remaining group
now adds the extra 306 ticks exactly for zero. This gives the
effect of complementing just the unread suffix in the formula for
queue length and alarm time. The proof compares the first events,
including all ticks before and after the edit.

The edit depends on a specified split and is used once. The result
does not assert that the edited row simulates an entirely different
cyclic tag run, or that this switch changes the halt predicate.

## Verification

Import `Rule30.ForwardLoomDrumRetime` in the namespace
`Rule30.ForwardLoom.Drum.Relay`. The compressed prefix certificate
`rerouted` checks all 954 ticks with unrestricted higher data.
`active`, `independent`, `first_bit` and `one_edit` locate the
actual single-cell change. `falls` proves the modified discharge.
`exact_time`, `delta` and `physical` give the first mark and the
stationary response for any prefix and any suffix.
