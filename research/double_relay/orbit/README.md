# A restored X test reaches every digit of a growing register

On one Rule 30 orbit an arbitrary binary X is debited and restored
twice at every launch. Its zero pulse reaches a second register at
arbitrarily distant sites. Every activated digit writes a raw bit,
changes a neighbor, and is reloaded on the next visit. The phase
of the second register increases by one each launch. The X test
controls whether its signed writes read as the phase or its bitwise
complement.

A single-cell intervention during X restoration can transfer the
**entire infinite orbit** to the trajectory for X XOR 2ⁱ. A separate
intervention in a written phase digit reverses a physical operation
on **every subsequent visit** to that digit.

## The two readings

Choose any natural X below 2ᵏ and an independent natural starting
phase Y. At launch n after this initialization, write N = Y+n.
One finite set of low taps at that launch allows an odometer decoder
to recover N modulo any chosen power of two. The signed result uses
a different observation, the writes made by the X pulse.

| X test | Signed writes at launch n | Change per launch |
|---|---:|---:|
| Positive | N | +1 |
| Zero | −N−1 | −1 |

[The count proof](../../../Rule30/DoubleRelayOrbitCount.lean) is simultaneous
at all precisions. For N below 2ʷ take the low w bits and one sign
bit. There is no precision parameter in the seed. The source of the
sign is the physical X zero cell, sent to the leading edge of the row
by a three-tick bridge. The two choices can have different tap
positions.

The raw phase always advances. The signed stream uses conditional
complementation of the written bits. This leaves two open problems,
changing X under control of the growing register and switching
directions between launches while preserving an independently
specified signed value.

## The first test and the launch

The [restored bank](../restore/README.md) starts with its X packet
at site 0. At tick 11k the X-zero cell is at site −7k+3. A five-cell
command with packed word 23 enters a three-tick bridge. The leftmost
one at tick L = 11k+3 is at S = −7k−3. Reading eastward from S gives

```text
1 1 0 q 1
```

where q is 1 exactly for X = 0. Each subsequent tick moves this
five-cell word one site west and complements q. The bridge also
works under a reversal of just the zero cell, with the opposite
leading bit in position 3. See [the wave proof](../../../Rule30/DoubleRelayOrbitWave.lean).

Coordinates for this finite launch row use ray j, physical site
S+j+t after t further ticks. Every negative ray initially holds zero.
Rays at or above 18k+16 are blank. A sufficient launch period P is
2^(12+10k), from the [two-ray period bound](../../../Rule30/RayPeriod.lean).
All rays j ≥ 0 return after P ticks. Measured before the bridge,
the entire X bank returns. Earlier waves leave data on negative rays.

The phase-zero input has a finite patch between a periodic western
exterior and a blank eastern exterior. The Python encoder reconstructs
the west by undoing one moving tick at a time. The next pair of
inverse bits and the position in the current tail determine the
next bit, so a repeated state certifies the whole new tail. A positive
phase Y uses the input advanced by P·Y ticks in moving coordinates.
[This seed is finite](../../../Rule30/DoubleRelayOrbitResult.lean), supported
in the interval from −18k−6−2P·Y to 9. The construction can be large.

## Where the writes occur

[The clock](../../../Rule30/DoubleRelayOrbitClock.lean) compares the launch
row with its image after P·2ⁱ ticks in moving coordinates. The first
changed ray scanning west is −Dᵢ. It exists because the leading 1
moves two rays per tick. The distances satisfy

```text
i < Dᵢ ≤ 2P·2ⁱ
Dᵢ < Dᵢ₊₁
```

Only the geometry of this launch is used to find the taps. For
every visit N = 2ⁱm, wait h = floor(Dᵢ/2) ticks after launch N and
set d = Dᵢ mod 2. Read A on ray −Dᵢ, B one ray farther west and Q
on ray −Dᵢ+3+d. [The visit proof](../../../Rule30/DoubleRelayOrbitVisit.lean)
and [the two-cell operation](../../../Rule30/DoubleRelayOrbitContact.lean)
give the following table. Primes denote values on the same rays
after the indicated delay.

| d | Q | A | Delay | A′ | B′ |
|---:|---|---|---:|---|---|
| 0 | q XOR (h mod 2) | 1 XOR (m mod 2) | 3 | A XOR Q | B XOR A′ |
| 1 | q XOR (h mod 2) | m mod 2 | 2 | A XOR Q | B XOR A |

Thus the output A′ XOR (1−d) XOR (h mod 2) is digit i of N XOR q,
where the XOR with q acts on that one digit. Reversing Q alone
reverses A′ in both cases. Reversing A′ alone after the operation
reverses the decision to change B at every later visit, even if
B has changed during the intervening wait. [The feedback proof](../../../Rule30/DoubleRelayOrbitCarry.lean)
uses the whole orbit after that one change.

For a general N, the signed reading for digit i uses the latest
active write with launch index 2ⁱ floor(N/2ⁱ). These are staggered
observations. [The forward-only version](../../../Rule30/DoubleRelayOrbitInput.lean)
reads the next active write and complements it, so the initialized
orbit needs no earlier observations. The low i bits of N recovered
from the odometer also suffice to schedule that next visit.

[The transfer proof](../../../Rule30/DoubleRelayOrbitTransfer.lean) reads the
next tap at the current output time and again P·2ⁱ ticks later.
Its change is the normalized written bit up to a fixed polarity
for this launch and digit. Exchanging the interval from ray
−Dᵢ₊₁+1 through −Dᵢ with its next phase reverses this change and
leaves the target alone at the edit time. This comparison exchanges
a finite block. The repeated neighbor comparison above edits one
cell.

## Changing the entire orbit at one site

[The digit proof](../../../Rule30/DoubleRelayOrbit.lean) and
[the full-row switch](../../../Rule30/DoubleRelayOrbitSwitch.lean) compare
inputs X and X XOR 2ⁱ with identical k, remaining tape and upper
packet. When digit i is being written the two complete rows differ
at exactly one site.

| Phase p | Tick | Physical site relative to the X packet | Condition |
|---:|---|---|---|
| 2 | 11i+2 | −7i+1 | Any X |
| 3 | 11i+3 | −7i+2 | 2ⁱ divides X |

That one toggle transfers the whole future to the alternate orbit.
The comparison includes the earlier stationary signed-router board
with its own placement. On the growing register, a phase-zero
intervention changing zero to 2ⁱ reverses the signed count using
each launch's own taps. The operation of the ordinary circuit
requires no interventions.

## Replay

```sh
lake build Rule30.DoubleRelayOrbitResult
python3 -m unittest discover -s tests -p test_double_relay_orbit.py -v
python3 -m research double_relay_orbit 0 2
python3 -m research double_relay_orbit 0 2 --edit 0 3
```

The Python driver finds the actual moving period of the finite
launch prefix and checks it directly. For a one-bit X the period
is 32,768 in both cases. The optional edit is made on the original
X computation before the phase offset.

| Initial X | Edit | First four distances | Signed results starting at phase 2 |
|---:|---|---|---|
| 0 | None | 2, 3, 7, 8 | −3, −4, −5, −6 |
| 0 | Restored bit at tick 3, site 2 | 1, 3, 10, 13 | 2, 3, 4, 5 |

The tests independently sample raw Rule 30 cones, check whole-row
comparisons, and replay both the single-cell and block interventions.
The search and replay costs can grow exponentially with k and the
requested precision. Lean names are under
`Rule30.Two.SignedRelay.Restore.Orbit`.
